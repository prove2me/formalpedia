-- Prove2me | solution 1 for green_duality_L2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:25.098227+00:00
-- url     : https://prove2.me/submissions/13da6807-1436-40f1-8a15-65291d0ce2e8

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_7e.hex_a3.Thm_diskGreen_symm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {f χ : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) (hfm : StronglyMeasurable f)
    (hχ : MemLp χ 2 (volume.restrict (ball (0 : ℂ) 1))) (hχm : StronglyMeasurable χ) :
    ∫ w, χ w * greenPotD f w ∂(volume.restrict (ball (0 : ℂ) 1)) = ∫ η, f η * greenPotD χ η ∂(volume.restrict (ball (0 : ℂ) 1)) := by
  set F : ℂ × ℂ → ℝ := fun p => χ p.1 * (diskGreen p.1 p.2 * f p.2)
  have hFm : StronglyMeasurable F :=
    (hχm.comp_measurable measurable_fst).mul ((measurable_diskGreen.stronglyMeasurable).mul
      (hfm.comp_measurable measurable_snd))
  set C := √greenL2Const * √(∫ η, f η ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)))
  have hχi : Integrable χ (volume.restrict (ball (0 : ℂ) 1)) := hχ.integrable (by norm_num)
  have hFint : Integrable F ((volume.restrict (ball (0 : ℂ) 1)).prod (volume.restrict (ball (0 : ℂ) 1))) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      exact (integrable_diskGreen_mul hf (mem_ball_zero_iff.1 hw).le).const_mul (χ w)
    · refine Integrable.mono' (hχi.norm.mul_const C) ?_ ?_
      · exact (hFm.norm.integral_prod_right' (ν := (volume.restrict (ball (0 : ℂ) 1)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
        have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have e : ∫ η, ‖F (w, η)‖ ∂(volume.restrict (ball (0 : ℂ) 1)) = ‖χ w‖ * ∫ η, |diskGreen w η| * |f η| ∂(volume.restrict (ball (0 : ℂ) 1)) := by
          rw [← integral_const_mul]; congr 1; funext η
          simp only [F, norm_mul, Real.norm_eq_abs]
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h := abs_integral_mul_le_sqrt (memLp_diskGreen hw1).abs hf.abs
        simp only [Pi.abs_apply, sq_abs] at h
        refine (le_abs_self _).trans (h.trans ?_)
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (diskGreen_sq_integrable hw1).2)
          (Real.sqrt_nonneg _)
  have hswap := integral_integral_swap (μ := (volume.restrict (ball (0 : ℂ) 1))) (ν := (volume.restrict (ball (0 : ℂ) 1))) (f := fun w η => F (w, η)) hFint
  simp only [F] at hswap
  calc ∫ w, χ w * greenPotD f w ∂(volume.restrict (ball (0 : ℂ) 1))
      = ∫ w, ∫ η, χ w * (diskGreen w η * f η) ∂(volume.restrict (ball (0 : ℂ) 1)) ∂(volume.restrict (ball (0 : ℂ) 1)) := by
        congr 1; funext w; unfold greenPotD; rw [integral_const_mul]
    _ = ∫ η, ∫ w, χ w * (diskGreen w η * f η) ∂(volume.restrict (ball (0 : ℂ) 1)) ∂(volume.restrict (ball (0 : ℂ) 1)) := hswap
    _ = ∫ η, f η * greenPotD χ η ∂(volume.restrict (ball (0 : ℂ) 1)) := by
        congr 1; funext η
        unfold greenPotD
        rw [← integral_const_mul]
        congr 1; funext w
        rw [diskGreen_symm w η]; ring
