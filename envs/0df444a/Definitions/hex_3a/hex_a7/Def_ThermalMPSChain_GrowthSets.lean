-- Prove2me | Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
-- name    : ThermalMPSChain_GrowthSets
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:42.298537+00:00
-- url     : https://prove2.me/theorems/3aa7a3d2-b9b3-5f93-99ec-477e7e545ad6
-- title:
--   Valid growth sets on the K-uniform line hypergraph and their counts P^(K)_{t,ℓ}
-- statement:
--   (Definition 7.1) The $n$-vertex $K$-uniform hypergraph on the line has edges $e_i=\{i,\dots,i+K-1\}$, $i\in[n-K+1]$. A valid growth set of size $t\ge1$ is a sequence of edges $e_1,\dots,e_t$ (ordered, repetitions allowed) such that $e_1$ contains vertex $1$ and, for all $2\le s\le t$, $e_s$ intersects $e_1\cup\cdots\cup e_{s-1}$. $P^{(K)}_{t,\ell}$ is the number of valid growth sets with $t$ edges whose union is $[\ell]$.
--
--   **Formalization Note** The count depends on the line length $n$, written $P^{(K)}_{n,t,\ell}$ in Lean (`growthCount K n t ℓ`); for $\ell\le n$ it does not depend on $n$, and it is $0$ for $\ell>n$, for $t=0$ and when $n<K$.
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Definition 7.1, p. 18

import Mathlib

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace ThermalMPSChain

open Classical

/-- The hyperedge `e_j = {j, j+1, …, j+K-1}` of the `K`-uniform hypergraph on the line
(1-based vertex labels; `j` is the starting vertex). -/
def edgeSites (K j : ℕ) : Finset ℕ := Finset.Icc j (j + K - 1)

/-- Definition 7.1 (valid growth set). A sequence `e_1, …, e_t` of hyperedges, given by their
starting vertices `e s`, is a valid growth set of size `t ≥ 1` if `e_1` contains vertex `1` and,
for all `2 ≤ s ≤ t`, `e_s` intersects `e_1 ∪ ⋯ ∪ e_{s-1}`. (Index `s : Fin t` is the paper's
`s + 1`.) -/
def IsValidGrowth (K : ℕ) {t : ℕ} (e : Fin t → ℕ) : Prop :=
  0 < t ∧ (∀ s : Fin t, s.val = 0 → 1 ∈ edgeSites K (e s)) ∧
    ∀ s : Fin t, 0 < s.val →
      (edgeSites K (e s) ∩
        (Finset.univ.filter (fun r : Fin t => r < s)).biUnion (fun r => edgeSites K (e r))).Nonempty

/-- The union `e_1 ∪ ⋯ ∪ e_t` of a sequence of hyperedges. -/
def growthUnion (K : ℕ) {t : ℕ} (e : Fin t → ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun s => edgeSites K (e s))

/-- The valid growth sets with `t` edges and union `[ℓ] = {1, …, ℓ}` on the `n`-vertex
`K`-uniform hypergraph on the line, whose edges are `e_i`, `i ∈ [n-K+1]`. A sequence is stored as
`e : Fin t → Fin (n + 1 - K)`, the edge `e s` starting at vertex `(e s).val + 1` (there is no edge
when `n < K`). Sequences are ordered and may repeat edges. -/
def growthSeqs (K n t ℓ : ℕ) : Finset (Fin t → Fin (n + 1 - K)) :=
  Finset.univ.filter (fun e =>
    IsValidGrowth K (fun s => (e s).val + 1) ∧
      growthUnion K (fun s => (e s).val + 1) = Finset.Icc 1 ℓ)

/-- `P^{(K)}_{t,ℓ}` (Definition 7.1): the number of distinct valid growth sets with `t` edges whose
union is `[ℓ]`, on the `n`-vertex `K`-uniform hypergraph on the line. -/
def growthCount (K n t ℓ : ℕ) : ℕ := (growthSeqs K n t ℓ).card

end ThermalMPSChain


