-- Prove2me | solution 1 for Kyprianou.Ch06.regenerationRestrictedClippedReward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:32:07.938586+00:00
-- url     : https://prove2.me/submissions/7415b6af-9f6d-4032-a291-dd19c4f4eb93

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The local-time regeneration law factors restricted expected clipped rewards. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hreg : LocalTimeRegeneration P F X L)
    (T : Omega → WithTop NNReal) (hT : IsStopTime F T)
    (hcontact : P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w} = 0)
    (D : Set Omega) (hD : @MeasurableSet Omega (InformationAtStop F T) D)
    (hShift : AEMeasurable (ShiftedLocalTimeTriple X L T) (P.restrict {w | T w ≠ ⊤ ∧ w ∈ D}))
    (hOrig : AEMeasurable (OriginalLocalTimeTriple X L) P)
    (d : NNReal) (delta : ℝ) :
    (∫ w in {w | T w ≠ ⊤ ∧ w ∈ D},
      min delta (((ShiftedLocalTimeTriple X L T w d).2.2:NNReal):ℝ) ∂P) =
      (P {w | T w ≠ ⊤ ∧ w ∈ D}).toReal *
        ∫ w, min delta (((OriginalLocalTimeTriple X L w d).2.2:NNReal):ℝ) ∂P := by
  let S : Set Omega := {w | T w ≠ ⊤ ∧ w ∈ D}
  let R := P.restrict S
  let f : (NNReal → ℝ × ℝ × NNReal) → ℝ := fun z => min delta ((z d).2.2:ℝ)
  have hf : Measurable f := measurable_const.min ((measurable_pi_apply d).snd.snd.coe_nnreal_real)
  have hmap : Measure.map (ShiftedLocalTimeTriple X L T) R =
      P S • Measure.map (OriginalLocalTimeTriple X L) P := by
    ext B hB
    rw [Measure.map_apply_of_aemeasurable hShift hB, Measure.smul_apply,
      Measure.map_apply_of_aemeasurable hOrig hB]
    have hPre : NullMeasurableSet ((ShiftedLocalTimeTriple X L T) ⁻¹' B) R :=
      hShift.nullMeasurable hB
    rw [show R ((ShiftedLocalTimeTriple X L T) ⁻¹' B) =
        P {w | T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L T w ∈ B} from ?_]
    · exact hreg T hT hcontact D hD B hB
    · rw [Measure.restrict_apply₀ hPre]
      congr 1
      ext w
      change (ShiftedLocalTimeTriple X L T w ∈ B ∧ (T w ≠ ⊤ ∧ w ∈ D)) ↔ _
      change _ ↔ (T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L T w ∈ B)
      tauto
  change MeasureTheory.integral R (fun w => f (ShiftedLocalTimeTriple X L T w)) =
    (P S).toReal * MeasureTheory.integral P (fun w => f (OriginalLocalTimeTriple X L w))
  rw [← integral_map hShift hf.aestronglyMeasurable,hmap,integral_smul_measure,
    integral_map hOrig hf.aestronglyMeasurable,smul_eq_mul]
