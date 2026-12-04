-- Prove2me | solution 1 for Kyprianou.Ch01.inverseReciprocalOccupationJointlyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:36:57.861551+00:00
-- url     : https://prove2.me/submissions/d590c053-dba7-440e-a4ac-3fdd123cfe9b

import Theorems.hex_b5.hex_44.Thm_Kyprianou_Ch01_measurableReciprocalOccupationFromJointIntegerProcess
import Theorems.hex_6d.hex_5a.Thm_Kyprianou_Ch01_measurableJointInverseReciprocalOccupationFromSections
import Mathlib
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set
open scoped NNReal ENNReal
set_option autoImplicit false

set_option maxHeartbeats 100000

attribute [local irreducible] inverseReciprocalOccupation reciprocalOccupation

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℤ)
    (hX : Measurable (fun p : Ω × ℝ≥0 => X p.2 p.1)) :
    Measurable
      (fun p : Ω × ℝ≥0 => inverseReciprocalOccupation X p.2 p.1) := by
  have hs : Measurable (Prod.swap : ℝ≥0 × Ω → Ω × ℝ≥0) := measurable_swap
  have h : ∀ s : ℝ≥0, Measurable (fun w : Ω => reciprocalOccupation X s w) :=
    measurableReciprocalOccupationFromJointIntegerProcess X (hX.comp hs)
  have hinv := measurableJointInverseReciprocalOccupationFromSections X h
  change Measurable ((fun q : ℝ≥0 × Ω => inverseReciprocalOccupation X q.1 q.2) ∘ Prod.swap)
  exact hinv.comp (measurable_swap (α := Ω) (β := ℝ≥0))
