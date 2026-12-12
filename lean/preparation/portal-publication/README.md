# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximum product for cross-intersecting multiset families

## Original statement

    For every admissible triple $(n,k,t)$, determine the exact maximum of $|\mathcal F|\,|\mathcal G|$ over all cross $t$-intersecting pairs of families of $k$-multisets on $[n]$. Give an explicit value or an evaluation rule in terms of the parameters, with a proof that some feasible pair attains it and that it bounds the product for every feasible pair.

## Source or original work

    Hongkui Wang and Xinmin Hou, The maximal sum of sizes of cross intersecting families for multisets, 2024 preprint, first version. Section Five, page ten, first question of Problem Five dot Four.

## Definitions and assumptions

    Let $n,k,t$ be integers with $n\ge 1$ and $1\le t\le k$, and write $[n]=\{1,\ldots,n\}$. A $k$-multiset $A$ on $[n]$ has nonnegative integer multiplicities $m_i(A)$ with $\sum_{i=1}^{n}m_i(A)=k$. Each family is a set of such multisets. The pair $(\mathcal F,\mathcal G)$ is cross $t$-intersecting if $\sum_{i=1}^{n}\min\{m_i(A),m_i(B)\}\ge t$ for every $A\in\mathcal F$ and every $B\in\mathcal G$. The two families may coincide. An empty family gives product zero.
