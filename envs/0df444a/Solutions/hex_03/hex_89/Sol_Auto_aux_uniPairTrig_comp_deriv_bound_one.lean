-- Prove2me | solution 1 for Auto.aux_uniPairTrig.comp_deriv_bound_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:00:55.925579+00:00
-- url     : https://prove2.me/submissions/c7449265-eda9-40a5-bfa2-ca44abffe209

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_ee.hex_18.Thm_Auto_aux_uniPairTrig_u_contDiff
public import Theorems.hex_94.hex_22.Thm_Auto_aux_uniPairTrig_scale_iteratedDeriv_norm_le
public import Theorems.hex_2b.hex_89.Thm_Auto_aux_uniPairTrig_u_deriv_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
open Auto.aux_uniPairTrig
namespace Auto.aux_uniPairTrig
theorem _root_.solution (g H : ℝ → ℝ)
    (hg : Differentiable ℝ g) (hH : ContDiff ℝ 1 H)
    (hg1 : ∀ x, ‖deriv g x‖ ≤ 1)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8) (x : ℝ) :
    ‖iteratedDeriv 1 (g ∘ u H) x‖ ≤ 64 / 5 := by
  rw [iteratedDeriv_succ, iteratedDeriv_zero, deriv_comp x (hg.differentiableAt)
    ((u_contDiff hH).differentiable_one.differentiableAt), u_deriv_eq hH]
  calc
    ‖deriv g (u H x) * (-(Real.pi / 2) * iteratedDeriv 1 H x)‖ =
        ‖deriv g (u H x)‖ * ‖-(Real.pi / 2) * iteratedDeriv 1 H x‖ := norm_mul _ _
    _ ≤ 1 * ((8 / 5 : ℝ) * 8) := by
      exact mul_le_mul (hg1 _) (scale_iteratedDeriv_norm_le 1 8 hH1 x)
        (norm_nonneg _) (by norm_num)
    _ = 64 / 5 := by norm_num
end Auto.aux_uniPairTrig
