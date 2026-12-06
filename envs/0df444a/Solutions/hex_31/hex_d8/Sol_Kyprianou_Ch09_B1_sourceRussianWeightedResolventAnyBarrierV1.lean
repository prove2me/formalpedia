-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianWeightedResolventAnyBarrierV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:53:22.527352+00:00
-- url     : https://prove2.me/submissions/519d298b-52df-470f-8ef3-5fb1c3aa1f9f

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_53.hex_56.Thm_Kyprianou_Ch08_StageB_clippedScalePrimitiveRightDerivativeV1
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Weighted scale-function calculus behind the direct original-measure
Russian resolvent. The tail factor is the Wiener--Hopf law of the drawdown
at exponential time. At an arbitrary barrier the boundary correction remains. -/
theorem solution (q p x z : ℝ) (W : ℝ → ℝ)
    (hp : 1 < p) (hx : 0 ≤ x)
    (hWneg : ∀ u < 0, W u = 0)
    (hWcont : ContinuousOn W (Ici 0))
    (hZcont : Continuous (scaleZ q W))
    (G : ℝ → ℝ)
    (hG : ∀ y, G y = scaleZ q W y - q / p * W y)
    (hInt : IntervalIntegrable (fun s => p * Real.exp (-p * s) * G (z - x + s))
      volume 0 x) :
    (∫ s in (0 : ℝ)..x, p * Real.exp (-p * s) * G (z - x + s)) +
      Real.exp (-p * x) * (p * G z / (p - 1)) =
      scaleZ q W (z - x) + Real.exp (-p*x) * ((scaleZ q W z - q*W z)/(p-1)) := by
  let H : ℝ → ℝ := fun s =>
    Real.exp (-p * s) * scaleZ q W (z - x + s)
  have hc : Continuous H := by
    dsimp [H]
    fun_prop
  have hD : ∀ s ∈ Ioo (0 : ℝ) x,
      HasDerivWithinAt H (-(p * Real.exp (-p * s) * G (z - x + s))) (Ioi s) s := by
    intro s _
    have hf : HasDerivWithinAt (fun t => scaleZ q W (z - x + t))
        (q * W (z - x + s)) (Ici s) s := by
      have h := Kyprianou.Ch08.StageB.clippedScalePrimitiveRightDerivativeV1
        W hWcont hWneg (-(z - x)) s
      simpa only [scaleZ, sub_neg_eq_add, add_comm] using (h.const_mul q).add_const 1
    have hArg : HasDerivAt (fun t : ℝ => -p * t) (-p) s := by
      simpa using (hasDerivAt_id s).const_mul (-p)
    have he : HasDerivWithinAt (fun t : ℝ => Real.exp (-p * t))
        (Real.exp (-p * s) * -p) (Ici s) s := hArg.exp.hasDerivWithinAt
    have hm := (he.fun_mul hf).mono Set.Ioi_subset_Ici_self
    apply hm.congr_deriv
    rw [hG]
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0] <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    hx hc.continuousOn hD hInt.neg
  rw [intervalIntegral.integral_neg] at hFTC
  have hCalc : (∫ s in (0 : ℝ)..x, p * Real.exp (-p * s) * G (z - x + s)) =
      scaleZ q W (z - x) - Real.exp (-p * x) * scaleZ q W z := by
    have he : z - x + x = z := by ring
    dsimp [H] at hFTC
    rw [he] at hFTC
    simpa using neg_eq_iff_eq_neg.mp hFTC
  have hBoundary : p * G z / (p - 1) =
      scaleZ q W z + (scaleZ q W z - q*W z)/(p-1) := by
    rw [hG]
    field_simp [show p ≠ 0 by linarith, show p-1 ≠ 0 by linarith]
    <;> ring
  rw [hCalc, hBoundary]
  ring
