-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.kernelFiniteIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:01:00.992215+00:00
-- url     : https://prove2.me/submissions/c55f81da-0e1f-4a79-942d-b5c799748343

import Mathlib
import Theorems.hex_ad.hex_7b.Thm_Kyprianou_Ch05_WorkerF_expWeightPrimitive
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Algebraic integral of the tilted jump kernel over a positive finite interval. -/
theorem solution
    (a b z : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ v in (0 : ℝ)..z, a * Real.exp (a*(z-v)) * Real.exp (-b*v)) =
      a/(a+b) * (Real.exp (a*z)-Real.exp (-b*z)) := by
  have hab : 0 < a+b := by linarith
  have he : (fun v : ℝ => a * Real.exp (a*(z-v)) * Real.exp (-b*v)) =
      fun v => (a/(a+b)*Real.exp (a*z)) * ((a+b)*Real.exp (-(a+b)*v)) := by
    funext v
    calc
      _ = a * Real.exp (a*z + (-(a+b)*v)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2 <;> ring
      _ = _ := by
        rw [Real.exp_add]
        field_simp [ne_of_gt hab]
        <;> ring
  rw [he, intervalIntegral.integral_const_mul,
    Kyprianou.Ch05.WorkerF.expWeightPrimitive (a+b) z hab]
  have h : Real.exp (a*z) * Real.exp (-(a+b)*z) = Real.exp (-b*z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc, mul_sub, mul_one, h]
