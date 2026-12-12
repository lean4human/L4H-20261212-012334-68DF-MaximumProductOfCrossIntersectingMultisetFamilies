import Target

private def allMultisets (n k : ℕ) : Finset (Multiset (Fin n)) :=
  (Finset.univ : Finset (Sym (Fin n) k)).image
    fun (M : Sym (Fin n) k) => (M : Multiset (Fin n))

private theorem mem_allMultisets {n k : ℕ} {M : Multiset (Fin n)} :
    M ∈ allMultisets n k ↔ M.card = k := by
  classical
  simp only [allMultisets, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, rfl⟩
    exact S.property
  · intro h
    exact ⟨(⟨M, h⟩ : Sym (Fin n) k), rfl⟩

private def feasible (n k t : ℕ) (A B : Finset (Multiset (Fin n))) : Prop :=
  (∀ M ∈ A, M.card = k) ∧
    (∀ M ∈ B, M.card = k) ∧
    (∀ M ∈ A, ∀ N ∈ B, t ≤ (M ∩ N).card)

private noncomputable def feasiblePairs (n k t : ℕ) :
    Finset (Finset (Multiset (Fin n)) × Finset (Multiset (Fin n))) := by
  classical
  exact ((allMultisets n k).powerset.product (allMultisets n k).powerset).filter
    fun pair => feasible n k t pair.1 pair.2

private noncomputable def maximumProduct (n k t : ℕ) : ℕ :=
  (feasiblePairs n k t).sup fun pair => pair.1.card * pair.2.card

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨maximumProduct, ?_⟩
  intro n k t hn ht htk
  change (∃ A B : Finset (Multiset (Fin n)),
    feasible n k t A B ∧ A.card * B.card = maximumProduct n k t) ∧
    (∀ A B : Finset (Multiset (Fin n)),
      feasible n k t A B → A.card * B.card ≤ maximumProduct n k t)
  have hnonempty : (feasiblePairs n k t).Nonempty := by
    refine ⟨(∅, ∅), ?_⟩
    change (∅, ∅) ∈
      ((allMultisets n k).powerset.product (allMultisets n k).powerset).filter
        (fun pair => feasible n k t pair.1 pair.2)
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
         Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    · simp [feasible]
  obtain ⟨pair, hpair, hmax⟩ :=
    Finset.exists_mem_eq_sup (feasiblePairs n k t) hnonempty
      (fun pair => pair.1.card * pair.2.card)
  constructor
  · exact ⟨pair.1, pair.2, (Finset.mem_filter.mp hpair).2, hmax.symm⟩
  · intro A B h
    have hA : A ⊆ allMultisets n k := by
      intro M hM
      exact mem_allMultisets.mpr (h.1 M hM)
    have hB : B ⊆ allMultisets n k := by
      intro M hM
      exact mem_allMultisets.mpr (h.2.1 M hM)
    have hAB : (A, B) ∈ feasiblePairs n k t := by
      change (A, B) ∈
        ((allMultisets n k).powerset.product (allMultisets n k).powerset).filter
          (fun pair => feasible n k t pair.1 pair.2)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr hA, Finset.mem_powerset.mpr hB⟩, h⟩
    exact Finset.le_sup (s := feasiblePairs n k t)
      (f := fun pair => pair.1.card * pair.2.card) hAB
