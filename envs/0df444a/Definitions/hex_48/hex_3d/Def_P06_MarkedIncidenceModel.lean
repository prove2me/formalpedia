-- Prove2me | Definitions.hex_48.hex_3d.Def_P06_MarkedIncidenceModel
-- name    : P06_MarkedIncidenceModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:20:19.922504+00:00
-- url     : https://prove2.me/theorems/483d4ed6-9cea-591f-8b12-11af76918ced
-- title:
--   Marked incidence cuts and exact CNF splits
-- statement:
--   The signed-list CNF incidence graph, its graph cuts and induced variable and clause side maps, and the contract for a marked-balanced bag and exact split semantics.
-- source:
--   Apply the marked tree separator to the actual occurrence graph and derive the side conditions of the signed-list incidence split semantics theorem.

import Definitions.hex_ae.hex_36.Def_P06_ActualIncidenceSplitBridge
import Definitions.hex_a6.hex_d7.Def_P06_MarkedTreeSeparatorModel

namespace MarkedIncidence

open TreewidthEncoding TreewidthEncoding.ActualIncidenceSplit

universe u v w
variable {V : Type u} {C : Type v}

/-- Variable and clause IDs remain distinct, even for identical clauses. -/
def occurrenceAdj (clauses : C → List (V × Bool)) : (V ⊕ C) → (V ⊕ C) → Prop
  | .inl x, .inr c | .inr c, .inl x => Incidence clauses c x
  | _, _ => False

def occurrenceGraph (clauses : C → List (V × Bool)) : SimpleGraph (V ⊕ C) where
  Adj := occurrenceAdj clauses
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> exact h
  loopless := by
    constructor
    intro x
    cases x <;> simp [occurrenceAdj]

variable [DecidableEq V] [DecidableEq C]

def side (left bag : Finset (V ⊕ C)) (x : V ⊕ C) : Side :=
  if x ∈ left then .left else if x ∈ bag then .separator else .right

def varSide (left bag : Finset (V ⊕ C)) : VarSide V := fun x => side left bag (.inl x)
def clauseSide (left bag : Finset (V ⊕ C)) : ClauseSide C := fun c => side left bag (.inr c)

variable [Fintype V] [Fintype C]

noncomputable scoped instance sepVars (vs : VarSide V) : Fintype (S vs) := Fintype.ofFinite _
noncomputable scoped instance sepClauses (cs : ClauseSide C) : Fintype (CS cs) := Fintype.ofFinite _

def Cut (clauses : C → List (V × Bool)) (left bag right : Finset (V ⊕ C)) : Prop :=
  Disjoint left bag ∧ Disjoint left right ∧ Disjoint bag right ∧
  left ∪ bag ∪ right = Finset.univ ∧
  ∀ x ∈ left, ∀ y ∈ right, ¬ (occurrenceGraph clauses).Adj x y

/-- The same bag pays for both kinds of separator vertices. The equivalence
holds simultaneously for every choice of the two outside assignments. -/
def Split (clauses : C → List (V × Bool)) (left bag : Finset (V ⊕ C)) : Prop :=
  let vs := varSide left bag
  let cs := clauseSide left bag
  ValidSides vs cs clauses ∧
  Fintype.card (S vs) + Fintype.card (CS cs) ≤ bag.card ∧
  ∀ (l : L vs → Bool) (r : R vs → Bool),
    splitCNFSat (leftMap vs cs clauses) (rightMap vs cs clauses)
      (separatorMap vs cs clauses) l r ↔
    ∃ a : V → Bool, (∀ c, clauseSatisfied a (clauses c)) ∧
      restrictLeft vs a = l ∧ restrictRight vs a = r

/-- To mark just the variables in B, take A = B.image Sum.inl. -/
def Statement : Prop :=
  ∀ {X : Type u} {Y : Type v} {I : Type w} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Fintype I] [DecidableEq I]
    (clauses : Y → List (X × Bool))
    (D : FiniteTreeDecomposition (occurrenceGraph clauses) I) (A : Finset (X ⊕ Y)),
    ∃ root : I, ∃ left right : Finset (X ⊕ Y),
      Cut clauses left (D.bags root) right ∧
      3 * (left ∩ A).card ≤ 2 * A.card ∧ 3 * (right ∩ A).card ≤ 2 * A.card ∧
      (D.bags root).card ≤ D.width + 1 ∧ Split clauses left (D.bags root)

end MarkedIncidence


