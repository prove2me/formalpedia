-- Prove2me | solution 1 for Formalism.L2.Th1.GD.IotaOK_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:53:26.60996+00:00
-- url     : https://prove2.me/submissions/dd6fd6be-1b5a-4ad8-bdd8-b9f232e145d4

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_05.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_QuadraticSemicharactersOfProductThetaMem
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Theorems.hex_3f.hex_72.Thm_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_sqrt_sq_c
import Theorems.hex_21.hex_21.Thm_Formalism_L2_Th1_GD_GramFrameLatticeLemmas_conj_omega
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom slice)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le normZ_one)
open GramFrameLatticeLemmas
namespace Formalism.L2.Th1.GD
theorem _root_.solution : IotaOK := by
  intro d hd p _ ι
  set s : ℂ := Complex.I * ((Real.sqrt d : ℝ) : ℂ) with hs
  have hs2 : s ^ 2 = -(d : ℂ) := sqrt_sq_c d
  have hω : omegaK d = (1 + s) / 2 := rfl
  have hns : ‖ι s‖ ^ 2 = ‖(d : ℂ_[p])‖ := by
    rw [← norm_pow, ← map_pow, hs2, map_neg, map_natCast, norm_neg]
  have hnat : ∀ k : ℕ, ‖(k : ℂ_[p])‖ ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
  have hint : ∀ k : ℤ, ‖(k : ℂ_[p])‖ ≤ 1 := by
    intro k
    obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using hnat j
    · simpa using hnat j
  have hk : (d : ℂ) + 1 = 4 * (((d + 1) / 4 : ℕ) : ℂ) := by
    have h4 : d + 1 = 4 * ((d + 1) / 4) := by omega
    exact_mod_cast h4
  have hω2 : omegaK d ^ 2 = omegaK d - (((d + 1) / 4 : ℕ) : ℂ) := by
    rw [hω]
    linear_combination (1 / 4 : ℂ) * hs2 - (1 / 4 : ℂ) * hk
  have hx2 : ι (omegaK d) ^ 2 = ι (omegaK d) - (((d + 1) / 4 : ℕ) : ℂ_[p]) := by
    rw [← map_pow, hω2, map_sub, map_natCast]
  have hx : ‖ι (omegaK d)‖ ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have h1 : ‖ι (omegaK d)‖ ^ 2 ≤ ‖ι (omegaK d)‖ := by
      rw [← norm_pow, hx2, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_neg]
      exact (hnat _).trans hlt.le
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [← hns, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  · intro m n
    refine ⟨?_, ?_⟩
    · rw [map_add, map_mul, map_intCast, map_intCast]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hint m) ?_)
      rw [norm_mul]
      exact mul_le_one₀ (hint n) (norm_nonneg _) hx
    · rw [← map_sub]
      have h1 : ((m : ℂ) + (n : ℂ) * omegaK d) - conj ((m : ℂ) + (n : ℂ) * omegaK d) = s * (n : ℂ) := by
        rw [map_add, map_mul, conj_omega, map_intCast, map_intCast, hω]
        ring
      rw [h1, map_mul, map_intCast]
end Formalism.L2.Th1.GD
