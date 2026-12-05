-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.supremumReflectedCDFRightDerivativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:54:01.389928+00:00
-- url     : https://prove2.me/submissions/9efd7c76-d8c9-4908-a202-2494f37d535f

import Theorems.hex_53.hex_56.Thm_Kyprianou_Ch08_StageB_clippedScalePrimitiveRightDerivativeV1
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology Kyprianou.Ch08.StageB
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false in
theorem solution (W : ℝ → ℝ) (hW : ContinuousOn W (Ici (0 : ℝ)))
    (hNeg : ∀ t < 0, W t = 0) (x y A s : ℝ)
    (hD : HasDerivWithinAt W (derivWithin W (Ici y) y) (Ici y) y) :
    HasDerivWithinAt
      (fun v : ℝ => A * W v / s - ∫ u in (0 : ℝ)..(max (v-x) 0), W u)
      (A * derivWithin W (Ici y) y / s - W (y-x)) (Ici y) y := by
  have h := (hD.const_mul (A/s)).sub (clippedScalePrimitiveRightDerivativeV1 W hW hNeg x y)
  have hFn : (fun v : ℝ => (A/s)*W v - ∫ u in (0 : ℝ)..(max (v-x) 0), W u) =
      (fun v : ℝ => A*W v/s - ∫ u in (0 : ℝ)..(max (v-x) 0), W u) := by
    funext v
    ring
  have hD' : (A/s)*derivWithin W (Ici y) y-W (y-x) =
      A*derivWithin W (Ici y) y/s-W (y-x) := by ring
  change HasDerivWithinAt (fun v : ℝ => (A/s)*W v - ∫ u in (0 : ℝ)..(max (v-x) 0), W u)
    ((A/s)*derivWithin W (Ici y) y-W (y-x)) (Ici y) y at h
  rwa [hFn,hD'] at h
