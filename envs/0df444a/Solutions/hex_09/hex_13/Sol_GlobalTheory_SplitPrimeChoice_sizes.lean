-- Prove2me | solution 1 for GlobalTheory.SplitPrimeChoice.sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:00:19.926138+00:00
-- url     : https://prove2.me/submissions/592288aa-8bb0-48a5-86b1-dea8607a4915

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
import Definitions.hex_15.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeSevenModSixteenGood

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
open GlobalTheory GlobalTheory.SplitPrimeChoice
namespace GlobalTheory.SplitPrimeChoice
theorem _root_.solution (eps C C₁ : ℝ) (he : 0 < eps) :
    ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ 2 ≤ Real.log x ∧ 3 ≤ x ^ (eps / 5) ∧ 800 * Real.log x ≤ x ^ (eps / 5) ∧
      2 * Real.log x ^ 2 ≤ x ^ (eps / 20) ∧ 16 * C * Real.log x ≤ x ^ (2 * eps) ∧ 8 * C₁ ≤ x ^ (eps / 5) := by
  have key : ∀ (c r s : ℝ), 0 < s → ∀ᶠ x : ℝ in atTop, c * Real.log x ^ r ≤ x ^ s := by
    intro c r s hs
    have h := ((isLittleO_log_rpow_rpow_atTop r hs).const_mul_left c).bound one_pos
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 s)] at hx
    exact (le_abs_self _).trans hx
  have h5 : 0 < eps / 5 := by positivity
  filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2,
    (tendsto_rpow_atTop h5).eventually_ge_atTop 3, key 800 1 _ h5,
    key 2 2 (eps / 20) (by positivity), key (16 * C) 1 (2 * eps) (by positivity),
    (tendsto_rpow_atTop h5).eventually_ge_atTop (8 * C₁)] with x h1 h2 h3 h4 h6 h7 h8
  rw [Real.rpow_one] at h4 h7
  rw [Real.rpow_two] at h6
  exact ⟨h1, h2, h3, h4, h6, h7, h8⟩
end GlobalTheory.SplitPrimeChoice
