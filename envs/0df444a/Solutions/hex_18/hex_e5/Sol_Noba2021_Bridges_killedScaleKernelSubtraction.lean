-- Prove2me | solution 1 for Noba2021.Bridges.killedScaleKernelSubtraction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:49:31.302212+00:00
-- url     : https://prove2.me/submissions/065fcf9a-d6c7-4af1-9ce0-4e7028c2b959

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (W J : ℝ → ℝ) (x a φ : ℝ) (hW : W a ≠ 0)
    (μ : Measure ℝ)
    (hX : Integrable (fun y => (Real.exp (-φ*y)*W x-W (x-y))*J y) μ)
    (hA : Integrable (fun y => (Real.exp (-φ*y)*W a-W (a-y))*J y) μ)
    (K : ℝ)
    (hK : (∫ y, (Real.exp (-φ*y)*W x-W (x-y))*J y ∂μ) =
      K+W x/W a*(∫ y, (Real.exp (-φ*y)*W a-W (a-y))*J y ∂μ)) :
    K=(∫ y, (W x/W a*W (a-y)-W (x-y))*J y ∂μ) := by
  let f (y : ℝ) := (Real.exp (-φ*y)*W x-W (x-y))*J y
  let h (y : ℝ) := (Real.exp (-φ*y)*W a-W (a-y))*J y
  let c := W x/W a
  have H (y : ℝ) : f y-c*h y = (c*W (a-y)-W (x-y))*J y := by
    have hh : c*W a = W x := div_mul_cancel₀ _ hW
    unfold f h
    linear_combination (-Real.exp (-φ*y)*J y)*hh
  change K=∫ y, (c*W (a-y)-W (x-y))*J y ∂μ
  simp_rw [← H]
  have JI := integral_sub (f := f) (g := fun y => c*h y) hX (hA.const_mul c)
  change (∫ y, f y-c*h y ∂μ) = (∫ y, f y ∂μ)-(∫ y, c*h y ∂μ) at JI
  rw [JI,integral_const_mul]
  change (∫ y, f y ∂μ) = K+c*(∫ y, h y ∂μ) at hK
  linarith
