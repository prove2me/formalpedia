-- Prove2me | solution 1 for image_mul_ofReal_setOf
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T17:34:47.574334+00:00
-- url     : https://prove2.me/submissions/bb4dd13b-38cd-4dba-8a1d-661c3e4b4ec2

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Norm

open Set
open Real

set_option autoImplicit false

theorem solution {r : ℝ} (hr : 0 < r) (P : ℝ → Prop) :
    (fun η : ℂ => (r : ℂ) * η) '' {η | P ‖η‖} = {z | P (‖z‖ / r)} := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrn : ‖(r : ℂ)‖ = r := by
    first
    | rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    | exact Complex.norm_of_nonneg hr.le
    | change Real.sqrt (Complex.normSq (r : ℂ)) = r
      simpa [Complex.normSq_apply, pow_two] using (Real.sqrt_mul_self hr.le)
  have hm (a b : ℂ) : ‖a * b‖ = ‖a‖ * ‖b‖ := by
    first
    | exact Complex.norm_mul a b
    | change Real.sqrt (Complex.normSq (a * b)) = Real.sqrt (Complex.normSq a) * Real.sqrt (Complex.normSq b)
      rw [map_mul, Real.sqrt_mul (Complex.normSq_nonneg a)]
    | exact?
  have hs (w : ℂ) : ‖(r : ℂ) * w‖ / r = ‖w‖ := by
    rw [hm, hrn, mul_div_cancel_left₀ _ hr.ne']
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [hs]
  · intro hz
    have he : (r : ℂ) * (z / (r : ℂ)) = z := by
      rw [mul_comm, div_mul_cancel₀ _ hr0]
    refine ⟨z / (r : ℂ), ?_, he⟩
    rwa [← hs (z / (r : ℂ)), he]
