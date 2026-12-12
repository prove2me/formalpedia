-- Prove2me | Definitions.hex_0f.hex_be.Def_P06B_ConnectedCNF
-- name    : P06B_ConnectedCNF
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T17:56:54.345688+00:00
-- url     : https://prove2.me/theorems/0fbe4350-12ab-57ac-bad8-d69fbe2cb22f
-- title:
--   Connected width-four CNF and raw-restriction query trees
-- statement:
--   Defines a connected family of width-four CNFs, its satisfiable and unsatisfiable variants, raw restrictions, strong variable sets, and adaptive query trees. The formal result predicate includes exact strong-set sizes and decision-tree depths.
-- source:
--   Connected raw-restriction separation, based on the P06-B research result.

import Definitions.hex_fd.hex_c5.Def_P06B_IndependentGadgets
import Definitions.hex_b5.hex_ac.Def_P06B_IndependentAdaptive
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

namespace P06BConnected

abbrev Var (t : ℕ) := Fin t × Fin 7
abbrev Assignment (t : ℕ) := Var t → Bool
abbrev Clause (t : ℕ) := List (Var t × Bool)

def litValue {t : ℕ} (ρ : Assignment t) (l : Var t × Bool) : Bool :=
  ρ l.1 == l.2

def clauseSat {t : ℕ} (ρ : Assignment t) (c : Clause t) : Prop :=
  c.any (litValue ρ) = true

def wideLeft {t : ℕ} (i : Fin t) : Clause t :=
  [((i, 0), true), ((i, 1), true), ((i, 2), true), ((i, 3), true)]

def wideRight {t : ℕ} (i : Fin t) : Clause t :=
  [((i, 0), false), ((i, 4), true), ((i, 5), true), ((i, 6), true)]

def linkLeft {t : ℕ} (i j : Fin t) : Clause t :=
  [((i, 0), false), ((j, 0), true)]

def linkRight {t : ℕ} (i j : Fin t) : Clause t :=
  [((i, 0), true), ((j, 0), false)]

def unequalLeft {t : ℕ} (i j : Fin t) : Clause t :=
  [((i, 0), true), ((j, 0), true)]

def unequalRight {t : ℕ} (i j : Fin t) : Clause t :=
  [((i, 0), false), ((j, 0), false)]

def wideSatisfied {t : ℕ} (ρ : Assignment t) : Prop :=
  ∀ i, clauseSat ρ (wideLeft i) ∧ clauseSat ρ (wideRight i)

def equalClauses {t : ℕ} (ρ : Assignment t) (i j : Fin t) : Prop :=
  clauseSat ρ (linkLeft i j) ∧ clauseSat ρ (linkRight i j)

def unequalClauses {t : ℕ} (ρ : Assignment t) (i j : Fin t) : Prop :=
  clauseSat ρ (unequalLeft i j) ∧ clauseSat ρ (unequalRight i j)

def chainEqual {t : ℕ} (ρ : Assignment t) : Prop :=
  ∀ n : ℕ, ∀ h : n + 1 < t,
    equalClauses ρ ⟨n, by omega⟩ ⟨n + 1, h⟩

def canonical {t : ℕ} (v : Var t) : Bool := v.2 == 1

def extendCenters {t : ℕ} (a : Fin t → Bool) : Assignment t :=
  fun v => if v.2 = 0 then a v.1 else true

def localSelected {t : ℕ} (q : Assignment t) (i : Fin t) : P06BFixed.Selected :=
  fun v => q (i, v)

def localAssignment {t : ℕ} (ρ : Assignment t) (i : Fin t) : P06BFixed.Assignment :=
  fun v => ρ (i, v)

def rawRestrict {t : ℕ} (q ρ : Assignment t) (c : Clause t) : Option (Clause t) :=
  if c.any (fun l => q l.1 && (ρ l.1 == l.2)) then none
  else some (c.filter fun l => q l.1 = false)

def residualWidth {t : ℕ} : Option (Clause t) → ℕ
  | none => 0
  | some c => c.length

def globalWideGood {t : ℕ} (q ρ : Assignment t) : Prop :=
  ∀ i, residualWidth (rawRestrict q ρ (wideLeft i)) ≤ 2 ∧
    residualWidth (rawRestrict q ρ (wideRight i)) ≤ 2

def baseClause {t : ℕ} (c : Clause t) : Prop :=
  (∃ i, c = wideLeft i ∨ c = wideRight i) ∨
  (∃ (n : ℕ) (hn : n + 1 < t),
    c = linkLeft ⟨n, by omega⟩ ⟨n + 1, hn⟩ ∨
      c = linkRight ⟨n, by omega⟩ ⟨n + 1, hn⟩)

def formulaSat {t : ℕ} (ρ : Assignment t) : Prop :=
  ∀ c, baseClause c → clauseSat ρ c

def unequalFormulaSat {t : ℕ} (ht : 0 < t) (ρ : Assignment t) : Prop :=
  formulaSat ρ ∧ unequalClauses ρ ⟨0, ht⟩ ⟨t - 1, by omega⟩

def satGood {t : ℕ} (q ρ : Assignment t) : Prop :=
  ∀ c, baseClause c → residualWidth (rawRestrict q ρ c) ≤ 2

def unsatGood {t : ℕ} (ht : 0 < t) (q ρ : Assignment t) : Prop :=
  satGood q ρ ∧
    residualWidth (rawRestrict q ρ (unequalLeft ⟨0, ht⟩ ⟨t - 1, by omega⟩)) ≤ 2 ∧
    residualWidth (rawRestrict q ρ (unequalRight ⟨0, ht⟩ ⟨t - 1, by omega⟩)) ≤ 2

def globalStrong {t : ℕ} (q : Assignment t) : Prop :=
  ∀ ρ, satGood q ρ

def fromFamily {t : ℕ} (a : Fin t → Fin 7 → Bool) : Assignment t :=
  fun v => a v.1 v.2

def globalCost {t : ℕ} (q : Assignment t) : ℕ :=
  P06BFixed.familySize (localSelected q)

def globalStrategy {t : ℕ} (ρ : Assignment t) : Assignment t :=
  fromFamily (P06BAdaptiveRelease.familyStrategy (localAssignment ρ))

def occurs {t : ℕ} (v : Var t) (c : Clause t) : Prop :=
  ∃ b, (v, b) ∈ c

def adjacent {t : ℕ} (u v : Var t) : Prop :=
  u ≠ v ∧ ∃ c, baseClause c ∧ occurs u c ∧ occurs v c

def globalUnsatStrong {t : ℕ} (ht : 0 < t) (q : Assignment t) : Prop :=
  ∀ ρ, unsatGood ht q ρ

inductive QueryTree (t : ℕ) where
  | leaf : QueryTree t
  | query : Var t → QueryTree t → QueryTree t → QueryTree t

def treeDepth {t : ℕ} : QueryTree t → ℕ
  | .leaf => 0
  | .query _ lo hi => 1 + max (treeDepth lo) (treeDepth hi)

def pathQueries {t : ℕ} (ρ : Assignment t) : QueryTree t → Finset (Var t)
  | .leaf => ∅
  | .query v lo hi =>
      insert v (if ρ v then pathQueries ρ hi else pathQueries ρ lo)

def pathSelection {t : ℕ} (ρ : Assignment t) (tree : QueryTree t) : Assignment t :=
  fun v => decide (v ∈ pathQueries ρ tree)

def FullResult (t : ℕ) (ht : 0 < t) : Prop :=
  (∃ ρ : Assignment t, formulaSat ρ) ∧
  (¬ ∃ ρ : Assignment t, unequalFormulaSat ht ρ) ∧
  (∀ v : Var t, Relation.ReflTransGen adjacent (⟨0, ht⟩, 0) v) ∧
  (∀ a : Fin t → Bool, wideSatisfied (extendCenters a) ∧
    ∀ i, extendCenters a (i, 0) = a i) ∧
  (∀ c : Clause t, baseClause c → c.length ≤ 4) ∧
  (∀ q : Assignment t, globalCost q =
    ((Finset.univ : Finset (Var t)).filter fun v => q v = true).card) ∧
  ((∃ q : Assignment t, globalStrong q ∧ globalCost q = 3 * t) ∧
    ∀ q : Assignment t, globalStrong q → 3 * t ≤ globalCost q) ∧
  ((∃ q : Assignment t, globalUnsatStrong ht q ∧ globalCost q = 3 * t) ∧
    ∀ q : Assignment t, globalUnsatStrong ht q → 3 * t ≤ globalCost q) ∧
  ((∃ tree : QueryTree t, treeDepth tree = 2 * t ∧
      ∀ ρ, satGood (pathSelection ρ tree) ρ) ∧
    ∀ tree : QueryTree t, (∀ ρ, satGood (pathSelection ρ tree) ρ) →
      2 * t ≤ treeDepth tree) ∧
  ((∃ tree : QueryTree t, treeDepth tree = 2 * t ∧
      ∀ ρ, unsatGood ht (pathSelection ρ tree) ρ) ∧
    ∀ tree : QueryTree t, (∀ ρ, unsatGood ht (pathSelection ρ tree) ρ) →
      2 * t ≤ treeDepth tree)

end P06BConnected


