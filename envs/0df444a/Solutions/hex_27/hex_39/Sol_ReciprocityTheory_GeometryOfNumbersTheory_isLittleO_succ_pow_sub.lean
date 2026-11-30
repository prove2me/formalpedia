-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.isLittleO_succ_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:09:35.659666+00:00
-- url     : https://prove2.me/submissions/09fe29c0-17d2-43cc-8314-86ef9db4b481

import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
theorem _root_.solution (D : ℕ) :
    (fun n : ℕ => ((n : ℝ) + 1) ^ (D + 1) - (n : ℝ) ^ (D + 1)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (D + 1)  := by
  have h : (fun n : ℕ => ((n : ℝ) + 1) ^ (D + 1) - (n : ℝ) ^ (D + 1)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (D + 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 + (n:ℝ)⁻¹) ^ (D+1) - 1) atTop (𝓝 0) := by
      have := ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_add 1).pow (D+1) |>.sub_const 1
      simpa using this
    rw [isLittleO_iff_tendsto']
    · refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n:ℝ) ≠ 0 := by positivity
      have e1 : (1 + (n:ℝ)⁻¹) = ((n:ℝ)+1)/n := by field_simp
      rw [e1, div_pow]; field_simp
    · filter_upwards [eventually_gt_atTop 0] with n hn h0
      have : (n:ℝ) ≠ 0 := by positivity
      exact absurd h0 (pow_ne_zero _ this)
  exact h
