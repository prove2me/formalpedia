-- Prove2me | Definitions.hex_e0.hex_de.Def_P06_SeparatorRectangleModel
-- name    : P06_SeparatorRectangleModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T08:40:38.956128+00:00
-- url     : https://prove2.me/theorems/e0de6649-aa43-50a7-80b3-bd0471590d4b
-- title:
--   Split constraint relations, separator keys and projected rectangles
-- statement:
--   A split relation has left and right assignments, Boolean separator variables, left-only and right-only constraints, and separator clauses each satisfied by a separator, left, or right condition. A key consists of the separator assignment and one left/right choice for each separator clause. Arbitrary observation maps may hide side variables by existential projection.
-- source:
--   P06 graph-encoding research record, 2026-12-15; separator rectangle component. Standard rectangle-cover arguments are not claimed as original.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

namespace TreewidthEncoding

abbrev SepKey (S C : Type*) := (S → Bool) × (C → Bool)

@[instance_reducible]
noncomputable def sepKeyFintype (S C : Type*) [Fintype S] [Fintype C] :
    Fintype (SepKey S C) := by
  classical
  exact inferInstance

def splitSat {L R S CS : Type*}
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (l : L → Bool) (r : R → Bool) : Prop :=
  ∃ s, leftBase l s ∧ rightBase r s ∧
    ∀ c, sOnly c s ∨ leftLit c s l ∨ rightLit c s r

def leftRectangle {L S CS : Type*}
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (key : SepKey S CS) (l : L → Bool) : Prop :=
  leftBase l key.1 ∧
    ∀ c, key.2 c = false → sOnly c key.1 ∨ leftLit c key.1 l

def rightRectangle {R S CS : Type*}
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (key : SepKey S CS) (r : R → Bool) : Prop :=
  rightBase r key.1 ∧
    ∀ c, key.2 c = true → sOnly c key.1 ∨ rightLit c key.1 r

def projectedSplit {L R S CS X : Type*}
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (leftObs : (L → Bool) → X) (rightObs : (R → Bool) → X)
    (x y : X) : Prop :=
  ∃ l r, leftObs l = x ∧ rightObs r = y ∧
    splitSat leftBase rightBase sOnly leftLit rightLit l r

def projectedLeft {L S CS X : Type*}
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (leftObs : (L → Bool) → X) (key : SepKey S CS) (x : X) : Prop :=
  ∃ l, leftObs l = x ∧ leftRectangle leftBase sOnly leftLit key l

def projectedRight {R S CS X : Type*}
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (rightObs : (R → Bool) → X) (key : SepKey S CS) (x : X) : Prop :=
  ∃ r, rightObs r = x ∧ rightRectangle rightBase sOnly rightLit key r

def SeparatorProjectionStatement {L R S CS X : Type*}
    [Fintype S] [Fintype CS] [Fintype X]
    (leftBase : (L → Bool) → (S → Bool) → Prop)
    (rightBase : (R → Bool) → (S → Bool) → Prop)
    (sOnly : CS → (S → Bool) → Prop)
    (leftLit : CS → (S → Bool) → (L → Bool) → Prop)
    (rightLit : CS → (S → Bool) → (R → Bool) → Prop)
    (leftObs : (L → Bool) → X) (rightObs : (R → Bool) → X) : Prop :=
  (∀ x y, projectedSplit leftBase rightBase sOnly leftLit rightLit leftObs rightObs x y ↔
    ∃ key, projectedLeft leftBase sOnly leftLit leftObs key x ∧
      projectedRight rightBase sOnly rightLit rightObs key y) ∧
  ((∀ x y, projectedSplit leftBase rightBase sOnly leftLit rightLit leftObs rightObs x y ↔ x = y) →
    Fintype.card X ≤ 2 ^ (Fintype.card S + Fintype.card CS))

end TreewidthEncoding


