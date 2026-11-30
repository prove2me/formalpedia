-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.expWindowSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:29:40.576269+00:00
-- url     : https://prove2.me/submissions/a9d85f8d-7fde-44ea-915a-629aea7afabf

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false


/-- Right-hand exponential difference quotient at zero. -/
theorem solution (a : ℝ) :
    Tendsto (fun h : ℝ => (Real.exp (a*h)-1)/h)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds a) := by
  have hd : HasDerivAt (fun h : ℝ => Real.exp (a*h)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).exp
  have hl := hd.tendsto_slope_zero_right
  simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using hl
