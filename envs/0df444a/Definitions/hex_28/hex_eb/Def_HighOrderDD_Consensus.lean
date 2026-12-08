-- Prove2me | Definitions.hex_28.hex_eb.Def_HighOrderDD_Consensus
-- name    : HighOrderDD_Consensus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:41.351403+00:00
-- url     : https://prove2.me/theorems/28eb8217-78b0-5d76-894c-c5abbf74f133
-- title:
--   ε-consensus splitting of $[0,1]$ into $q$ bins
-- statement:
--   Let $f_1,\dots,f_K$ be densities on $[0,1]$, $\mu_j(A)=\int_A f_j$ and $F_j=\mu_j([0,1])$. Bins $A_c$, $c$ ranging over a set of $q$ labels, form an **$\varepsilon$-consensus splitting** if they are measurable, pairwise disjoint and cover $[0,1]$, and
--   $$|\mu_j(A_c)-F_j/q|\le\varepsilon F_j/q\qquad\text{for every } j \text{ and every bin } c.$$
--
--   **Formalization Note** The paper's bins are unions of the subintervals cut out by finitely many cut points; here any measurable bins are allowed (the paper's are a special case). $q$ is the number of labels.
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, End Matter, 'Efficient approximate construction', p. 8

import Mathlib

set_option autoImplicit false

/-!
ε-consensus splittings of `[0, 1]` (L. Kim and M. Marvian, *High-order dynamical decoupling in the
weak-coupling regime*, arXiv:2602.05343v2, End Matter, "Efficient approximate construction", p. 8).
-/

noncomputable section

open MeasureTheory

namespace HighOrderDD

/-- Bins `A_c`, `c ∈ β` (`q = |β|` bins), form an **ε-consensus splitting** of `[0, 1]` for the
densities `f_1, …, f_K` (arXiv:2602.05343v2, p. 8): the bins are measurable, pairwise disjoint and
cover `[0, 1]`, and with `μ_j(A) = ∫_A f_j` and `F_j = μ_j([0, 1])`,
`|μ_j(A_c) - F_j/q| ≤ ε F_j/q` for every `j` and every bin `c`. -/
def IsConsensusSplitting {β : Type*} {K : ℕ} (ε : ℝ) (f : Fin K → ℝ → ℝ) (A : β → Set ℝ) :
    Prop :=
  (∀ c, MeasurableSet (A c)) ∧ Pairwise (fun c d => Disjoint (A c) (A d)) ∧
    (⋃ c, A c) = Set.Icc 0 1 ∧
    ∀ j c, |(∫ τ in A c, f j τ) - (∫ τ in (0 : ℝ)..1, f j τ) / Nat.card β| ≤
      ε * (∫ τ in (0 : ℝ)..1, f j τ) / Nat.card β

end HighOrderDD


