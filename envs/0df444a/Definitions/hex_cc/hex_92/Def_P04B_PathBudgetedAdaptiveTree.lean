-- Prove2me | Definitions.hex_cc.hex_92.Def_P04B_PathBudgetedAdaptiveTree
-- name    : P04B_PathBudgetedAdaptiveTree
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T16:26:48.932838+00:00
-- url     : https://prove2.me/theorems/cc92ace7-6036-521c-9a4a-3b8d1ec07d63
-- title:
--   Residual-budget ordered adaptive trees and fixed schedules
-- statement:
--   A query node spends b units from the currently available budget and gives each child the residual budget. The type indices enforce the per-path budget and round limits. Fixed schedules are encoded by spending from the residual budget; their natural-number list representation is proved equivalent for schedule bounds and attainment.
-- source:
--   P04 research event P04:v3:20261206T132815Z:01; formalized here only as an abstract ordered-tree capacity subresult.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace P04BCapacity

def allocationCapacity : Nat → Nat → Nat
  | 0, _ => 1
  | r + 1, q => (Finset.range (q + 1)).sup
      (fun b => (b + 1) * allocationCapacity r (q - b))

/-- An ordered adaptive tree: a node using `b` queries has `b+1` ordered
answer intervals, and each child receives the remaining budget. -/
inductive PrefixTree : Nat → Nat → Type
  | leaf {r q} : PrefixTree r q
  | query {r q} (b : Fin (q + 1))
      (children : Fin (b.val + 1) → PrefixTree r (q - b.val)) :
      PrefixTree (r + 1) q

def PrefixTree.leafCount : {r q : Nat} → PrefixTree r q → Nat
  | _, _, .leaf => 1
  | _, _, .query b children =>
      Finset.univ.sum (fun a : Fin (b.val + 1) => PrefixTree.leafCount (children a))

/-- A fixed round-budget schedule represented by spending from the remaining
budget at each successive round. -/
inductive BudgetVector : Nat → Nat → Type
  | done {q} : BudgetVector 0 q
  | spend {r q} (b : Fin (q + 1))
      (rest : BudgetVector r (q - b.val)) : BudgetVector (r + 1) q

def BudgetVector.product {r q : Nat} : BudgetVector r q → Nat
  | .done => 1
  | .spend b rest => (b.val + 1) * rest.product

def BudgetVector.total {r q : Nat} : BudgetVector r q → Nat
  | .done => 0
  | .spend b rest => b.val + rest.total

def BudgetVector.values {r q : Nat} : BudgetVector r q → List Nat
  | .done => []
  | .spend b rest => b.val :: rest.values

def totalBudget {r : Nat} (budget : Fin r → Nat) : Nat :=
  Finset.univ.sum budget

def branchProduct {r : Nat} (budget : Fin r → Nat) : Nat :=
  Finset.univ.prod (fun i => budget i + 1)

end P04BCapacity


