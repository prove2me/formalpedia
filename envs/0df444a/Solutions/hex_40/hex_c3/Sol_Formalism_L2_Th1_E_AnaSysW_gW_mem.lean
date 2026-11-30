-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.gW_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:18.841115+00:00
-- url     : https://prove2.me/submissions/40b1793a-1f3d-4be2-8134-657666ec1d29

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_8f.hex_43.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_const
import Theorems.hex_2a.hex_f9.Thm_Formalism_L2_Th1_E_AnaSysW_inW_sgStar
import Theorems.hex_11.hex_ab.Thm_Formalism_L2_Th1_E_AnaSysW_fExp_cancel
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_2c.hex_7d.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_const
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_5e.hex_0b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_const
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_0c.hex_02.Thm_Formalism_L2_Th1_E_AnaSys_fExp_cancel
import Theorems.hex_2a.hex_97.Thm_Formalism_L2_Th1_F_TaylorWp_T_const
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_dd.hex_e7.Thm_Formalism_L2_Th1_F_sgStarBasic
import Theorems.hex_66.hex_66.Thm_Formalism_L2_Th1_F_sgStarFixed
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (t : ℂ) (ht : t ∈ L.lattice) : ∃ ε : ℂ_[l], ‖ε‖ = 1 ∧ gW l L ι W t = C ε * X := by
  have hs : F.semiChar L t = 1 ∨ F.semiChar L t = -1 := by
    unfold F.semiChar
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hss : F.semiChar L t * F.semiChar L t = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  have hfun : F.opU L t (F.sgStar L) = fun z => F.semiChar L t * F.sgStar L z := by
    funext z
    rw [← F.sgStarFixed L t z ht, ← mul_assoc, hss, one_mul]
  refine ⟨ι (F.semiChar L t), ?_, ?_⟩
  · rcases hs with h | h <;> rw [h] <;> simp
  · have hσ : Rd l ι W (F.sgStar L) (X * B.fExp (-(phW l L ι W))) :=
      ⟨(F.sgStarBasic L).1.analyticAt 0, inW_sgStar l L ι W⟩
    have h := ((Rd.const l ι W (F.semiChar L t)).mul hσ).2
    unfold gW
    rw [hfun, h]
    linear_combination (C (ι (F.semiChar L t)) * X) * fExp_cancel l L ι W
end Formalism.L2.Th1.E.AnaSysW
