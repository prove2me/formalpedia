-- Prove2me | solution 1 for GlobalTheory.ChoiceOfModulus.eventually_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:05.373809+00:00
-- url     : https://prove2.me/submissions/48d89cc3-205e-4e8f-bf17-68681cbd6899

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_20.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadCharsCountOfDensity
import Definitions.hex_5d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSumStatement
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_88.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSumStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_1c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeThreeModEightGood
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ChoiceOfModulus
namespace GlobalTheory.ChoiceOfModulus
theorem _root_.solution {eps : ℝ} (he : 0 < eps) (C₁ C : ℝ) :
    ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ 2 ≤ x ^ (eps / 5) ∧
      (1 / 4) * Real.log x ^ 2 * Real.log 8 ≤ x ^ (eps / 5) ∧
      Real.log 8 + x ^ (eps / 5) ≤ x ^ (eps / 4) ∧
      4 * (C₁ * (8 * Real.exp (x ^ (eps / 5))) ^ ((1 : ℝ) / 4)) ≤
        Real.exp (x ^ (eps / 5)) ^ ((9 : ℝ) / 10) ∧
      16 * C * Real.log x ≤ x ^ (2 * eps) := by
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have t5 : Tendsto (fun x : ℝ => x ^ (eps / 5)) atTop atTop := tendsto_rpow_atTop (by positivity)
  have t20 : Tendsto (fun x : ℝ => x ^ (eps / 20)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have tE : Tendsto (fun x : ℝ => Real.exp (x ^ (eps / 5)) ^ ((13 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_exp_atTop.comp t5)
  have o1 := (isLittleO_log_rpow_rpow_atTop (s := eps / 5) 2 (by positivity)).bound
    (c := 4 / Real.log 8) (by positivity)
  have o2 := (isLittleO_log_rpow_atTop (r := 2 * eps) (by positivity)).bound
    (c := 1 / (16 * |C| + 1)) (by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℝ), t5.eventually_ge_atTop 2,
    t5.eventually_ge_atTop (Real.log 8), t20.eventually_ge_atTop 2,
    tE.eventually_ge_atTop (4 * |C₁| * 8 ^ ((1 : ℝ) / 4)), o1, o2] with x h4 h2 h8 h20 hE b1 b2
  have hx : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  refine ⟨h4, h2, ?_, ?_, ?_, ?_⟩
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_two, div_mul_eq_mul_div, le_div_iff₀ hl8] at b1
    linarith
  · have : x ^ (eps / 4) = x ^ (eps / 5) * x ^ (eps / 20) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    rw [this]; nlinarith
  · have hX : 0 < Real.exp (x ^ (eps / 5)) := Real.exp_pos _
    have : Real.exp (x ^ (eps / 5)) ^ ((9 : ℝ) / 10) =
        Real.exp (x ^ (eps / 5)) ^ ((13 : ℝ) / 20) * Real.exp (x ^ (eps / 5)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hX]; norm_num
    rw [this, Real.mul_rpow (by norm_num) hX.le]
    have h0 : 0 ≤ Real.exp (x ^ (eps / 5)) ^ ((1 : ℝ) / 4) := by positivity
    have h1 : 4 * C₁ * 8 ^ ((1 : ℝ) / 4) ≤ 4 * |C₁| * 8 ^ ((1 : ℝ) / 4) := by
      gcongr; exact le_abs_self _
    calc _ = (4 * C₁ * 8 ^ ((1 : ℝ) / 4)) * Real.exp (x ^ (eps / 5)) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1.trans hE) h0
  · rw [Real.norm_of_nonneg hlx, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at b2
    have := le_abs_self C
    nlinarith
end GlobalTheory.ChoiceOfModulus
