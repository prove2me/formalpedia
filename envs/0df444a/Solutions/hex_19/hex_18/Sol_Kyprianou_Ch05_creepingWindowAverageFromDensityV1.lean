-- Prove2me | solution 1 for Kyprianou.Ch05.creepingWindowAverageFromDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:39:28.044366+00:00
-- url     : https://prove2.me/submissions/e5f2ac4a-93b1-485b-b990-8a6b7536e2a7

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
/-- Convert the occupation density identity into a real interval integral. -/
theorem solution
    (p : Real → Real) (V : Measure Real) (d : Real)
    (hd : 0 ≤ d) (hp : ∀ t : Real, 0 < t → 0 ≤ p t)
    (hm : ∀ x r : Real, 0 < x → 0 < r →
      AEStronglyMeasurable p (volume.restrict (Ioc x (x+r))))
    (hId : ((volume : Measure Real).restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (p t)) = ENNReal.ofReal d • V.restrict (Ioi 0))
    (x r : Real) (hx : 0 < x) (hr : 0 < r) :
    (∫ t in x..(x+r), p t) = d * (V (Ioc x (x+r))).toReal := by
  have hsub : Ioc x (x+r) ⊆ Ioi (0 : Real) :=
    fun t ht => hx.trans ht.1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc x (x+r))] p :=
    (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall (fun t ht => hp t (hsub ht)))
  have h := congrArg (fun M : Measure Real => M (Ioc x (x+r))) hId
  change ((volume : Measure Real).restrict (Ioi 0)).withDensity
    (fun t => ENNReal.ofReal (p t)) (Ioc x (x+r)) =
    (ENNReal.ofReal d • V.restrict (Ioi 0)) (Ioc x (x+r)) at h
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub] at h
  rw [intervalIntegral.integral_of_le (by linarith : x ≤ x+r),
    integral_eq_lintegral_of_nonneg_ae hnn (hm x r hx hr), h]
  simp [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd]
