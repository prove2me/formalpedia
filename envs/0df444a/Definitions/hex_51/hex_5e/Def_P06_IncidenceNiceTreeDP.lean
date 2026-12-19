-- Prove2me | Definitions.hex_51.hex_5e.Def_P06_IncidenceNiceTreeDP
-- name    : P06_IncidenceNiceTreeDP
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T23:42:04.447025+00:00
-- url     : https://prove2.me/theorems/515ee451-1a57-5d7d-9044-94ea58701f38
-- title:
--   Finite nice-tree incidence dynamic programming semantics
-- statement:
--   A finite nice-tree model over signed clause-variable incidence occurrences, selector-indexed subtree tables, explicit edge introduction, variable forgetting, clause-selector summation, and common-selector joins.
-- source:
--   continue-incidence-ips/release-nice-tree-dp; informed by execute-incidence-tree-dp/IncidenceTreeDP.lean and continue-incidence-ips/IncidenceIPS.lean

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! A finite, selector-synchronous nice-tree model for incidence factors.
This package proves the full subtree table invariant for this model; it does
not identify its scalar tables with the published tensor-slot representation. -/
namespace P06IncidenceNiceTreeDP

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- One signed occurrence in a clause-variable incidence graph. -/
abbrev Incidence (Clause Variable : Type*) := Clause × Variable × Bool

/-- Ordinary literal weight: `u` or `1+u`, according to the signed edge. -/
def literalWeight {Variable : Type*} (x : Variable → R)
    (v : Variable) (useU : Bool) : R := if useU then x v else 1 + x v

/-- With the selector held fixed, an edge contributes its literal exactly
when its clause is selected. -/
def incidenceWeight {Clause Variable : Type*} (x : Variable → R)
    (s : Clause → Bool) : Incidence Clause Variable → R
  | (c, v, useU) => if s c then literalWeight x v useU else 1

/-- A finite nice-tree syntax. `forgetVariable` and `forgetClause` are
unary boundary transitions; clause forgetting sums the two selector branches.
The selector remains globally indexed so both children of a join use exactly
the same choice for every clause still represented by that key. -/
inductive NiceTree (Clause Variable : Type*) where
  | leaf : NiceTree Clause Variable
  | introduceEdge : Incidence Clause Variable → NiceTree Clause Variable → NiceTree Clause Variable
  | forgetVariable : Variable → NiceTree Clause Variable → NiceTree Clause Variable
  | forgetClause : Clause → NiceTree Clause Variable → NiceTree Clause Variable
  | join : NiceTree Clause Variable → NiceTree Clause Variable → NiceTree Clause Variable
  deriving DecidableEq

/-- Edge occurrences stored in a subtree, preserving multiplicity. -/
def edgeList {Clause Variable : Type*} : NiceTree Clause Variable → List (Incidence Clause Variable)
  | .leaf => []
  | .introduceEdge e t => e :: edgeList t
  | .forgetVariable _ t => edgeList t
  | .forgetClause _ t => edgeList t
  | .join l r => edgeList l ++ edgeList r

/-- Clause-selector sum used by the forget transition. -/
def forgetSelector {Clause : Type*} [DecidableEq Clause]
    (T : (Clause → Bool) → R) (c : Clause) (s : Clause → Bool) : R :=
  T (Function.update s c false) + T (Function.update s c true)

/-- Dynamic-programming table. Every table entry has one globally fixed
selector assignment; no child may independently resample shared choices. -/
def dpTable {Clause Variable : Type*} [DecidableEq Clause]
    (x : Variable → R) : NiceTree Clause Variable → (Clause → Bool) → R
  | .leaf, _ => 1
  | .introduceEdge e t, s => dpTable x t s * incidenceWeight x s e
  | .forgetVariable _ t, s => dpTable x t s
  | .forgetClause c t, s => forgetSelector (dpTable x t) c s
  | .join l r, s => dpTable x l s * dpTable x r s

/-- Direct subtree semantics: multiply all processed incidence factors under
one common selector, with a sum over each clause-forget branch. The recursive
clauses are the standard finite sum/product interpretation of the tree. -/
def subtreeSemantics {Clause Variable : Type*} [DecidableEq Clause]
    (x : Variable → R) : NiceTree Clause Variable → (Clause → Bool) → R
  | .leaf, _ => 1
  | .introduceEdge e t, s => subtreeSemantics x t s * incidenceWeight x s e
  | .forgetVariable _ t, s => subtreeSemantics x t s
  | .forgetClause c t, s =>
      subtreeSemantics x t (Function.update s c false) +
        subtreeSemantics x t (Function.update s c true)
  | .join l r, s => subtreeSemantics x l s * subtreeSemantics x r s

/-- Every stored edge occurrence is processed once in the tree syntax. -/
def occurrencesOnce {Clause Variable : Type*} (t : NiceTree Clause Variable) : Prop :=
  (edgeList t).Nodup

/-- The subtree invariant: for every node and every selector assignment, the
DP table is exactly the finite incidence-factor semantics of its subtree. -/
theorem subtree_table_invariant {Clause Variable : Type*} [DecidableEq Clause]
    (x : Variable → R) (t : NiceTree Clause Variable) (s : Clause → Bool) :
    dpTable x t s = subtreeSemantics x t s := by
  induction t generalizing s with
  | leaf => simp [dpTable, subtreeSemantics]
  | introduceEdge e t ih => simp [dpTable, subtreeSemantics, ih]
  | forgetVariable v t ih => simp [dpTable, subtreeSemantics, ih]
  | forgetClause c t ih => simp [dpTable, subtreeSemantics, forgetSelector, ih]
  | join l r ihl ihr => simp [dpTable, subtreeSemantics, ihl, ihr]

/-- At a join both subtrees receive the identical global selector function;
there is no independent child-selector quantification. -/
theorem join_uses_common_selector {Clause Variable : Type*} [DecidableEq Clause]
    (x : Variable → R) (l r : NiceTree Clause Variable) (s : Clause → Bool) :
    dpTable x (.join l r) s = dpTable x l s * dpTable x r s := by simp [dpTable]

/-- Edge introduction multiplies precisely one occurrence's selected
literal; when the clause is unselected it is the identity factor. -/
theorem edge_introduction_semantics {Clause Variable : Type*} [DecidableEq Clause]
    (x : Variable → R) (e : Incidence Clause Variable)
    (t : NiceTree Clause Variable) (s : Clause → Bool) :
    dpTable x (.introduceEdge e t) s = dpTable x t s * incidenceWeight x s e := by
  simp [dpTable]

/-- Forgetting a variable changes no already processed factor and cannot
cause its incidence factors to be introduced a second time. The occurrence
list is unchanged by the forget transition. -/
theorem variable_forget_preserves_occurrences {Clause Variable : Type*}
    (v : Variable) (t : NiceTree Clause Variable) :
    edgeList (.forgetVariable v t) = edgeList t := rfl

/-- A forgotten clause is evaluated by its two exclusive selector choices. -/
theorem clause_forget_sum_semantics {Clause Variable : Type*} [DecidableEq Clause]
    (x : Variable → R) (c : Clause) (t : NiceTree Clause Variable)
    (s : Clause → Bool) :
    dpTable x (.forgetClause c t) s =
      dpTable x t (Function.update s c false) +
        dpTable x t (Function.update s c true) := by
  simp [dpTable, forgetSelector]

/-- At a join, edge occurrences are exactly the concatenation of child lists.
If the whole list has no duplicates, no occurrence is duplicated across
children. -/
theorem join_occurrences_nodup {Clause Variable : Type*}
    (l r : NiceTree Clause Variable)
    (h : (edgeList (.join l r)).Nodup) :
    (edgeList l).Nodup ∧ (edgeList r).Nodup ∧
      ∀ e, e ∈ edgeList l → e ∈ edgeList r → False := by
  have hp := (List.nodup_append.mp h)
  exact ⟨hp.1, hp.2.1, fun e hl hr => hp.2.2 e hl e hr rfl⟩

/-- Ordinary selector polynomial for a complete list of incidence edges. -/
def fixedSelectorProduct {Clause Variable : Type*}
    (x : Variable → R) (s : Clause → Bool) : List (Incidence Clause Variable) → R
  | [] => 1
  | e :: es => incidenceWeight x s e * fixedSelectorProduct x s es

/-- The direct edge weight of a joined edge-list split factors exactly when
both children are interpreted under the same selector assignment. -/
theorem fixedSelectorProduct_append {Clause Variable : Type*}
    (x : Variable → R) (s : Clause → Bool)
    (left right : List (Incidence Clause Variable)) :
    fixedSelectorProduct x s (left ++ right) =
      fixedSelectorProduct x s left * fixedSelectorProduct x s right := by
  induction left with
  | nil => simp [fixedSelectorProduct]
  | cons e es ih => simp [fixedSelectorProduct, ih, mul_assoc]

/-- Subtrees containing only edge introduction, variable forget, and joins;
these are exactly the nodes for which a fixed-selector edge-product
interpretation has no selector sum. -/
def selectorPreserving {Clause Variable : Type*} :
    NiceTree Clause Variable → Prop
  | .leaf => True
  | .introduceEdge _ t => selectorPreserving t
  | .forgetVariable _ t => selectorPreserving t
  | .forgetClause _ _ => False
  | .join l r => selectorPreserving l ∧ selectorPreserving r

/-- For every selector-preserving subtree, the table is the ordinary product
of its edge occurrences. This gives an independent list-based interpretation
of edge introduction and join, including multiplicity. -/
theorem subtree_edge_product_invariant {Clause Variable : Type*}
    [DecidableEq Clause] (x : Variable → R)
    (t : NiceTree Clause Variable) (s : Clause → Bool)
    (h : selectorPreserving t) :
    dpTable x t s = fixedSelectorProduct x s (edgeList t) := by
  induction t generalizing s with
  | leaf => simp [dpTable, fixedSelectorProduct, edgeList]
  | introduceEdge e t ih =>
      simp only [selectorPreserving] at h
      simp [dpTable, edgeList, fixedSelectorProduct, ih s h, mul_comm, mul_left_comm, mul_assoc]
  | forgetVariable v t ih =>
      simp only [selectorPreserving] at h
      simp [dpTable, edgeList, ih s h]
  | forgetClause c t ih => simp [selectorPreserving] at h
  | join l r ihl ihr =>
      simp only [selectorPreserving] at h
      rw [dpTable, ihl s h.1, ihr s h.2, edgeList,
        fixedSelectorProduct_append]


/-- Unselected incidence edges contribute the multiplicative identity. -/
theorem unselected_incidence_is_unit {Clause Variable : Type*}
    (x : Variable → R) (c : Clause) (v : Variable) (useU : Bool)
    (s : Clause → Bool) (h : s c = false) :
    incidenceWeight x s (c, v, useU) = 1 := by simp [incidenceWeight, h]

end P06IncidenceNiceTreeDP


