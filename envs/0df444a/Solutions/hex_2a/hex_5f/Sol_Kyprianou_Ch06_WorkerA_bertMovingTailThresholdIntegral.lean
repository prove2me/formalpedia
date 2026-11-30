-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertMovingTailThresholdIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:33:39.778457+00:00
-- url     : https://prove2.me/submissions/1e769b09-b0bb-4e3d-af70-ec0a37d99c69

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Integrating a moving tail threshold recovers the capped reciprocal rate. -/
theorem solution (mu : Measure Real) [SFinite mu] (s : Set Real)
    (r : Real → Real) (hr : Measurable r) (T : Real) :
    (∫⁻ t in Ioc (0 : Real) T, mu (s ∩ {x | t ≤ r x}) ∂volume) =
      ∫⁻ x in s, ENNReal.ofReal (min T (r x)) ∂mu := by
  let F (t x : Real) : ENNReal := if t ≤ r x then 1 else 0
  have hF : Measurable (Function.uncurry F) := by
    exact measurable_const.ite
      (measurableSet_le measurable_fst (hr.comp measurable_snd)) measurable_const
  have hl (t : Real) : (∫⁻ x in s, F t x ∂mu) = mu (s ∩ {x | t ≤ r x}) := by
    have he : F t = ({x | t ≤ r x} : Set Real).indicator (fun _ => 1) := by
      funext x
      rfl
    rw [he,lintegral_indicator_const (measurableSet_le measurable_const hr),
      one_mul,Measure.restrict_apply (measurableSet_le measurable_const hr),inter_comm]
  simp_rw [← hl]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr
  intro x
  have he : (fun t => F t x) = (Iic (r x)).indicator (fun _ => 1) := by
    funext t
    rfl
  rw [he,lintegral_indicator_const measurableSet_Iic,one_mul,
    Measure.restrict_apply measurableSet_Iic]
  rw [show Iic (r x) ∩ Ioc 0 T = Ioc 0 (min T (r x)) by
    ext t
    simp [and_assoc,and_comm,and_left_comm],Real.volume_Ioc,sub_zero]
