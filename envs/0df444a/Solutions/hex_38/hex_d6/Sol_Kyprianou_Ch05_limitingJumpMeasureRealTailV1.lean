-- Prove2me | solution 1 for Kyprianou.Ch05.limitingJumpMeasureRealTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:42:37.127375+00:00
-- url     : https://prove2.me/submissions/3d1f32c7-49f6-4e3c-ae55-03260d7b7cf4

import Theorems.hex_a7.hex_1a.Thm_Kyprianou_Ch05_limitingJumpMeasureTailV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
/-- Convert the nonnegative tail integral to a real integral. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (a b : Real) (ha : 0 < a) (hb : 0 ≤ b)
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) < ⊤) :
    ((Measure.map (fun p : Real × Real => (p.2-p.1,p.1))
      ((volume.prod Pi).restrict {p : Real × Real | 0 < p.1 ∧ p.1 < p.2}))
      (Ioi a ×ˢ Ioi b)).toReal =
      ∫ y in Ici (0 : Real), (if b < y then (Pi (Ioi (a+y))).toReal else 0) ∂volume := by
  rw [Kyprianou.Ch05.limitingJumpMeasureTailV1 Pi a b ha.le hb]
  let g : Real → ENNReal := fun y => Pi (Ioi (a+y))
  have hg : Antitone g := by
    intro x y hxy
    exact measure_mono (Ioi_subset_Ioi (add_le_add_right hxy a))
  have hmeas : Measurable (fun y => if b < y then g y else 0) :=
    hg.measurable.ite measurableSet_Ioi measurable_const
  have hfinite : ∀ᵐ y ∂volume.restrict (Ici (0 : Real)),
      (if b < y then g y else 0) < ⊤ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
    by_cases h : b < y
    · simp only [if_pos h,g]
      exact hfin (a+y) (add_pos_of_pos_of_nonneg ha hy)
    · simp [h]
  rw [← integral_toReal hmeas.aemeasurable hfinite]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : b < y <;> simp [h,g]
