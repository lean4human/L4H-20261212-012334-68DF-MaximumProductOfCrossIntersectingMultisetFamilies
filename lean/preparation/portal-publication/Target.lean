import Mathlib

def wishpool_target_prop : Prop :=
  ∃ maximumProduct : ℕ → ℕ → ℕ → ℕ,
    ∀ n k t : ℕ, 1 ≤ n → 1 ≤ t → t ≤ k →
      let feasible (A B : Finset (Multiset (Fin n))) : Prop :=
        (∀ M ∈ A, M.card = k) ∧
        (∀ M ∈ B, M.card = k) ∧
        (∀ M ∈ A, ∀ N ∈ B, t ≤ (M ∩ N).card)
      (∃ A B : Finset (Multiset (Fin n)),
        feasible A B ∧ A.card * B.card = maximumProduct n k t) ∧
      (∀ A B : Finset (Multiset (Fin n)),
        feasible A B → A.card * B.card ≤ maximumProduct n k t)
