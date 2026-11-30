-- Prove2me | solution 1 for Formalism.L2.Th1.D.omega_integral_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:36:33.069746+00:00
-- url     : https://prove2.me/submissions/26f26e5c-37bd-460d-9561-e738a723280d

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_1c.hex_08.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_ThetaInZIsThetaLog
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_c5.hex_6f.Def_Formalism_GaussJetBounds_ThmAEntryFull
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_ad.hex_63.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_ThetaLogIsSubst
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cf.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ThetaIntegerIsSSubstitution
import Theorems.hex_1e.hex_62.Thm_P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__norm_iter_c6ab79c48f38
import Theorems.hex_ae.hex_0c.Thm_P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__frob_step_a29d6eb3fa78
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_b4.hex_db.Thm_Formalism_L2_Th1_D_KernelCokernelKilling_norm_iter
import Theorems.hex_92.hex_df.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual2
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus BHyp Unram entLog oneLog thetaZ thetaOne frameJet frameJetOne
  nablaO)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp OmOK lamF thetaLog sSub zLin)
namespace Formalism.L2.Th1.D
theorem _root_.solution : OmOKOf := by
  intro K0 K _ _ _ _ l ν _ σ j hU hj om oms hO hT
  refine ⟨fun r s => ?_, fun r s => ?_, fun a b hab => ?_⟩
  · unfold conjJ
    rw [hj, hj]
    exact ⟨CohomologyFunctoriality₂.norm_iter hU (hO.1 r).1 _, CohomologyFunctoriality₂.norm_iter hU (hO.1 r).2 _⟩
  · unfold conjJ
    exact ⟨CohomologyFunctoriality₂.frob_step j hU hj (hO.1 r).1 (hO.2 r).1 s,
      CohomologyFunctoriality₂.frob_step j hU hj (hO.1 r).2 (hO.2 r).2 s⟩
  · unfold conjJ
    have hE : Even (2 * ν) := even_two_mul ν
    have key : ∑ r, σ^[a.val] (oms r) * σ^[b.val] (om r) = if a = b then 1 else 0 := by
      by_cases ha : a.val % 2 = 0
      · have hb : b.val % 2 = 0 := by omega
        have h := TranslateJetMomentLawAnyIdempotentLevel.dual2 hE σ hO.2 hT b a
        rw [Fintype.sum_prod_type, Fintype.sum_bool] at h
        simp only [mXY, TranslateJetMomentLawAnyIdempotentLevel.pXY, ha, hb, if_true] at h
        simp only [Bool.true_eq_false, if_false, mul_zero, Finset.sum_const_zero, zero_add] at h
        have e : (if a = b then (1 : K0) else 0) = if b = a then 1 else 0 := by
          by_cases hab' : a = b
          · rw [if_pos hab', if_pos hab'.symm]
          · rw [if_neg hab', if_neg (fun h => hab' h.symm)]
        rw [e, ← h]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      · have hb : ¬ b.val % 2 = 0 := by omega
        have h := TranslateJetMomentLawAnyIdempotentLevel.dual2 hE σ hO.2 hT a b
        rw [Fintype.sum_prod_type, Fintype.sum_bool] at h
        simp only [mXY, TranslateJetMomentLawAnyIdempotentLevel.pXY, ha, hb, if_false] at h
        simp only [Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero, add_zero,
          if_true] at h
        exact h
    have h2 := congrArg j key
    rw [map_sum] at h2
    simp only [map_mul] at h2
    rw [h2]
    split_ifs <;> simp
end Formalism.L2.Th1.D
