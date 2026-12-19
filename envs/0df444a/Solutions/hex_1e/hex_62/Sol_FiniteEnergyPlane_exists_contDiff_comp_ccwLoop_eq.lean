-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiff_comp_ccwLoop_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T06:40:52.594503+00:00
-- url     : https://prove2.me/submissions/62d4a18b-0cd0-47bd-9569-9c4aac11b323

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_81.hex_98.Thm_FiniteEnergyPlane_contDiffOn_comp_arg
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff Real

theorem exists_contDiff_comp_ccwLoop_eq_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : ℝ → F) (hμ : ContDiff ℝ ∞ μ) (hper : Function.Periodic μ 1) :
    ∃ h : ℂ → F, ContDiff ℝ ∞ h ∧ ∀ t : ℝ, h (ccwLoop 1 t) = μ t := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set H : ℂ → F := fun ζ => (1 - b ζ) • μ (Complex.arg ζ / (2 * π)) with hHdef
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      have : H =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
        have : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
        simp [hHdef, this]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have hon : ContDiffOn ℝ ∞ H {0}ᶜ :=
        (contDiff_const.sub b.contDiff).contDiffOn.smul (contDiffOn_comp_arg hμ hper)
      exact hon.contDiffAt (isOpen_compl_singleton.mem_nhds hζ)
  refine ⟨H, hH, fun t => ?_⟩
  have hc1 : ccwLoop 1 t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
  have hb0 : b (ccwLoop 1 t) = 0 := b.zero_of_le_dist (by
    rw [dist_zero_right, hc1, Complex.norm_exp_ofReal_mul_I]; norm_num)
  have harg : μ (Complex.arg (ccwLoop 1 t) / (2 * π)) = μ t := by
    rw [hc1, Complex.arg_exp_mul_I, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
    have : (2 * π * t - (toIocDiv Real.two_pi_pos (-π) (2 * π * t) : ℝ) * (2 * π)) / (2 * π) =
        t - (toIocDiv Real.two_pi_pos (-π) (2 * π * t) : ℤ) * 1 := by
      field_simp
    rw [this, hper.sub_int_mul_eq]
  simp only [hHdef, hb0, sub_zero, one_smul, harg]

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : ℝ → F) (hμ : ContDiff ℝ ∞ μ) (hper : Function.Periodic μ 1) :
    ∃ h : ℂ → F, ContDiff ℝ ∞ h ∧ ∀ t : ℝ, h (ccwLoop 1 t) = μ t :=
  exists_contDiff_comp_ccwLoop_eq_aux μ hμ hper
