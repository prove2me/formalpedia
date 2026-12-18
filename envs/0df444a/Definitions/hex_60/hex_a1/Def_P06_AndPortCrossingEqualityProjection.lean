-- Prove2me | Definitions.hex_60.hex_a1.Def_P06_AndPortCrossingEqualityProjection
-- name    : P06_AndPortCrossingEqualityProjection
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T11:52:18.29648+00:00
-- url     : https://prove2.me/theorems/60a1bf44-b4f8-5b11-b3d5-b2916a240367
-- title:
--   Exact AND projection on distinct crossing-edge ports
-- statement:
--   For disjoint left and right vertex sets, one independently indexed edge-output port is selected for each right vertex. Fixing all left-side input ports to true and existentially projecting all other output ports and the formula's auxiliary variables makes the selected output observation exactly equal to the right-side input bit string. Distinct right endpoints force selected edge witnesses to be injective.
-- source:
--   P06 general-CNF treewidth research candidate; exact port-projection bridge.

import Mathlib.Data.Finset.Card

namespace TreewidthEncoding

/-- `encoded` is the relation after existentially projecting all auxiliary
variables. Exactness quantifies over every input and every independent edge
output port, in both directions. -/
def ExactAndProjection {V E : Type*}
    (source target : E → V)
    (encoded : (V → Bool) → (E → Bool) → Prop) : Prop :=
  ∀ input output, encoded input output ↔
    ∀ e, output e = (input (source e) && input (target e))

/-- Lift an assignment on the right-side vertex ports to all graph inputs,
fixing the left side to one and all vertices outside both sides to zero. -/
def separatedInput {V : Type*} [DecidableEq V]
    (leftSide rightSide : Finset V)
    (x : {v // v ∈ rightSide} → Bool) (v : V) : Bool :=
  if v ∈ leftSide then true else if hv : v ∈ rightSide then x ⟨v, hv⟩ else false

/-- Existentially hide all output ports except the selected crossing-edge
outputs, along with the auxiliary variables already hidden by `encoded`. -/
def observedProjection {V E R : Type*}
    (encoded : (V → Bool) → (E → Bool) → Prop)
    (inputFor : (R → Bool) → V → Bool) (witness : R → E)
    (x z : R → Bool) : Prop :=
  ∃ output, encoded (inputFor x) output ∧ ∀ r, output (witness r) = z r

/-- Each right-side vertex has a selected crossing edge, its source lies on
 the fixed-one left side, and its target is that vertex. Exact AND projection
then makes selected output observations equal to the right input string;
the selected output ports are distinct. -/
def AndPortCrossingEqualityProjectionStatement
    {V E : Type*} [DecidableEq V]
    (leftSide rightSide : Finset V)
    (source target : E → V)
    (encoded : (V → Bool) → (E → Bool) → Prop)
    (witness : {v // v ∈ rightSide} → E) : Prop :=
  Disjoint leftSide rightSide →
    (∀ r, source (witness r) ∈ leftSide) →
    (∀ r, target (witness r) = r.1) →
    ExactAndProjection source target encoded →
    Function.Injective witness ∧
      (∀ x z, observedProjection encoded (separatedInput leftSide rightSide)
        witness x z ↔ z = x)

end TreewidthEncoding


