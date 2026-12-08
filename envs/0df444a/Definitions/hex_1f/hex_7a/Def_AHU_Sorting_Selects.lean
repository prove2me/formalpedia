-- Prove2me | Definitions.hex_1f.hex_7a.Def_AHU_Sorting_Selects
-- name    : AHU_Sorting_Selects
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:54.689741+00:00
-- url     : https://prove2.me/theorems/1f7a3c97-cdb9-5019-b0f2-5f19028f0382
-- title:
--   The k-th smallest element and a decision tree that selects it (§3.6–3.7)
-- statement:
--   For distinct elements $a_1,\dots,a_n$ of a linearly ordered set, $a_m$ is the **$k$th smallest** if exactly $k-1$ of the elements are smaller than $a_m$. A decision tree whose leaves are labelled by indices $m\in\{1,\dots,n\}$ **selects the $k$th smallest element** if, for every input of $n$ distinct elements of any linearly ordered set, the leaf reached is labelled with the index of the $k$th smallest element.
--
--   **Formalization Note.** Indices are `Fin n` (0-based). "Exactly $k-1$ smaller" is written $\#\{i : a_i<a_m\}+1=k$, so no natural-number subtraction occurs; if $k=0$ or $k>n$ no tree selects the $k$th smallest of $n\ge1$ elements.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §3.6–3.7, pp. 97–100 (in particular p. 100, "Let T be the decision tree of an algorithm for finding the kth smallest element in S")

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree

/-!
# A decision tree that selects the `k`th smallest element — AHU §3.6–3.7, pp. 97–101

Aho, Hopcroft & Ullman (1974), §3.7 (p. 100): "Let `S = {a_1, a_2, …, a_n}` be a set of `n`
distinct elements. Let `T` be the decision tree of an algorithm for finding the `k`th smallest
element in `S`." The output of the tree is the element found; leaves are labelled with the index
`m` of the element `a_m` they output.

`a_m` is the `k`th smallest element of `a_0, …, a_{n-1}` (distinct) iff exactly `k − 1` of the
elements are smaller than `a_m`.
-/

namespace AHU.Sorting

/-- `a m` is the `k`th smallest of `a 0, …, a (n-1)` (for distinct elements): exactly `k − 1`
elements are smaller than `a m`. -/
def IsKthSmallest {n : ℕ} {α : Type} [LinearOrder α] (a : Fin n → α) (m : Fin n) (k : ℕ) :
    Prop :=
  (Finset.univ.filter (fun i : Fin n => a i < a m)).card + 1 = k

/-- `Selects T k`: on every input of `n` distinct elements of a linearly ordered set, the leaf
reached outputs (the index of) the `k`th smallest element. -/
def Selects {n : ℕ} (T : DecisionTree n (Fin n)) (k : ℕ) : Prop :=
  ∀ (α : Type) [LinearOrder α] (a : Fin n → α), Function.Injective a →
    IsKthSmallest a (T.eval a) k

end AHU.Sorting


