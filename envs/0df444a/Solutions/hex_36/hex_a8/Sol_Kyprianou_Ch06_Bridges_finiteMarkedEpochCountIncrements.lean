-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteMarkedEpochCountIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:15:49.703079+00:00
-- url     : https://prove2.me/submissions/07932a7d-4813-4ef1-9921-980b7111e2a2

import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Restrict
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- On a finite marked epoch set, subtracting cumulative natural counts is exactly the count on the intervening half-open time rectangle. -/
theorem solution
    {E : Type} (z : NNReal → Option E) (A : Set E)
    (s t : NNReal) (hst : s ≤ t)
    (hfin : {u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, z u = some e ∧ e ∈ A}.Finite) :
    ({u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, z u = some e ∧ e ∈ A}).ncard -
    ({u : NNReal | 0 < u ∧ u ≤ s ∧ ∃ e, z u = some e ∧ e ∈ A}).ncard =
    ({u : NNReal | s < u ∧ u ≤ t ∧ ∃ e, z u = some e ∧ e ∈ A}).ncard := by
  let U : Set NNReal := {u | 0 < u ∧ u ≤ s ∧ ∃ e, z u = some e ∧ e ∈ A}
  let V : Set NNReal := {u | s < u ∧ u ≤ t ∧ ∃ e, z u = some e ∧ e ∈ A}
  let W : Set NNReal := {u | 0 < u ∧ u ≤ t ∧ ∃ e, z u = some e ∧ e ∈ A}
  have hEq : W = U ∪ V := by
    ext u
    constructor
    · intro hu
      rcases le_or_gt u s with hs | hs
      · exact Or.inl ⟨hu.1,hs,hu.2.2⟩
      · exact Or.inr ⟨hs,hu.2.1,hu.2.2⟩
    · rintro (hu | hv)
      · exact ⟨hu.1,hu.2.1.trans hst,hu.2.2⟩
      · exact ⟨zero_le.trans_lt hv.1,hv.2.1,hv.2.2⟩
  have hdis : Disjoint U V := by
    rw [Set.disjoint_left]
    intro u hu hv
    exact (not_lt_of_ge hu.2.1) hv.1
  have hfU : U.Finite := hfin.subset (fun u hu => ⟨hu.1,hu.2.1.trans hst,hu.2.2⟩)
  have hfV : V.Finite := hfin.subset (fun u hu => ⟨zero_le.trans_lt hu.1,hu.2.1,hu.2.2⟩)
  change W.ncard - U.ncard = V.ncard
  rw [hEq,Set.ncard_union_eq hdis hfU hfV,Nat.add_sub_cancel_left]
