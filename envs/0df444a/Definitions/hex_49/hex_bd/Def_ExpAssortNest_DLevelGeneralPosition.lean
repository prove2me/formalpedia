-- Prove2me | Definitions.hex_49.hex_bd.Def_ExpAssortNest_DLevelGeneralPosition
-- name    : ExpAssortNest_DLevelGeneralPosition
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:05:16.610721+00:00
-- url     : https://prove2.me/theorems/49bdbb46-7970-5b1a-8d12-d740eb7f7448
-- title:
--   Assumption 15 — general position for the d-level tree (printed and item-level forms)
-- statement:
--   For $S$ in the family and distinct nests $N\neq N'$ with $N\cap S\neq\emptyset\neq N'\cap S$ and $N\cap S\subsetneq N$ or $N'\cap S\subsetneq N'$ (with $N\cap S$ meaning $\mathrm{Leaf}(N)\cap S$):
--   $$\frac{P(N\mid S)}{P(N\mid[n])}\cdot\frac{\sum_{K\in\mathrm{Ch}(N)}v_K([n])}{\sum_{K\in\mathrm{Ch}(N)}v_K(S)}\neq\frac{P(N'\mid S)}{P(N'\mid[n])}\cdot\frac{\sum_{K\in\mathrm{Ch}(N')}v_K([n])}{\sum_{K\in\mathrm{Ch}(N')}v_K(S)}.$$
--   `GeneralPositionTree` is the printed form over all pairs of internal nodes; `GeneralPositionItemLevel` the same over pairs of parents of items only.
--
--   **Formalization Note** The printed form is violated identically whenever a nest $N$ with $\mathrm{Leaf}(N)\subseteq S$ has a parent partially offered in $S$ (the two quantities coincide); the item-level form is implied by it and is what Propositions 17–18 use.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Assumption 15, p. 42

import Mathlib
import Definitions.hex_07.hex_fc.Def_ExpAssortNest_DLevelModel

namespace ExpAssortNest

/-!
# Assumption 15 (General Position D-level Tree)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Assumption 15, p. 42: for all `S ∈ S` and any two distinct nests `N ≠ N'`
with `N ∩ S ≠ ∅`, `N' ∩ S ≠ ∅` and at least one of `N ∩ S ⊊ N`, `N' ∩ S ⊊ N'`,
`P(N|S)/P(N|[n]) · ∑_{K ∈ Ch(N)} v_K([n]) / ∑_{K ∈ Ch(N)} v_K(S)` differs from the same
quantity for `N'`.

**Formalization Note.**
* `a15Quantity S N` is the displayed quantity; `N ∩ S` is `leaves N ∩ S`.
* `GeneralPositionTree F` is the printed assumption over all pairs of distinct internal nodes
  (including the root and nested pairs). As printed it fails identically whenever a nest `N`
  with `Leaf(N) ⊆ S` has a parent `N'` with `Leaf(N') ∩ S ⊊ Leaf(N')` (both quantities are then
  equal for every parameter value), so it is unsatisfiable for many trees and designs.
* `GeneralPositionItemLevel F` asks the same only for pairs of nodes that are parents of
  items (the item-level nests `N_par(i)`), which is how the paper uses it ("only used later
  to distinguish different candidates", p. 42; proof of Proposition 17, p. 44). It is implied
  by the printed assumption.
-/

namespace DLevelNL

variable {n m : ℕ} (T : DLevelNL n m)

/-- The quantity compared in Assumption 15. -/
noncomputable def a15Quantity (S : Finset (Fin n)) (N : Fin m) : ℝ :=
  T.nestProb S N / T.nestProb Finset.univ N * (T.childSum Finset.univ N / T.childSum S N)

/-- Assumption 15 as printed (all pairs of distinct internal nodes), for a family `F`. -/
def GeneralPositionTree (F : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ F, ∀ N N' : Fin m, N ≠ N' →
    (T.leaves N ∩ S).Nonempty → (T.leaves N' ∩ S).Nonempty →
    (T.leaves N ∩ S ⊂ T.leaves N ∨ T.leaves N' ∩ S ⊂ T.leaves N') →
      T.a15Quantity S N ≠ T.a15Quantity S N'

/-- Assumption 15 for pairs of item-level nests (parents of items) only. -/
def GeneralPositionItemLevel (F : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ F, ∀ i j : Fin n, T.parItem i ≠ T.parItem j →
    (T.leaves (T.parItem i) ∩ S).Nonempty → (T.leaves (T.parItem j) ∩ S).Nonempty →
    (T.leaves (T.parItem i) ∩ S ⊂ T.leaves (T.parItem i) ∨
      T.leaves (T.parItem j) ∩ S ⊂ T.leaves (T.parItem j)) →
      T.a15Quantity S (T.parItem i) ≠ T.a15Quantity S (T.parItem j)

end DLevelNL

end ExpAssortNest


