-- Prove2me | solution 1 for Auto.aux_uniPairTrig.u_iteratedDeriv_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:50:50.314893+00:00
-- url     : https://prove2.me/submissions/4511253a-5577-401c-868f-79c45a5ed9dc

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_d9.hex_fc.Thm_Auto_aux_uniPairTrig_u_iteratedDeriv

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
open Auto.aux_uniPairTrig
namespace Auto.aux_uniPairTrig
theorem _root_.solution {H : ℝ → ℝ} (q : ℕ) (hq : 0 < q) (C : ℝ)
    (hH : ∀ x, ‖iteratedDeriv q H x‖ ≤ C) (x : ℝ) :
    ‖iteratedDeriv q (u H) x‖ ≤ (8 / 5 : ℝ) * C := by
  rw [u_iteratedDeriv q hq]
  calc
    ‖-(Real.pi / 2) * iteratedDeriv q H x‖ = |Real.pi / 2| *
        ‖iteratedDeriv q H x‖ := by rw [norm_mul, Real.norm_eq_abs, abs_neg]
    _ ≤ (8 / 5 : ℝ) * C := by
      gcongr
      · rw [abs_of_nonneg (by positivity)]
        nlinarith [Real.pi_lt_d2]
      · exact hH x
end Auto.aux_uniPairTrig
