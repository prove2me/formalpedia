-- Prove2me | solution 2 for Formalism.L2.KerInert.MMOnb.coord_of_OK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:12.891005+00:00
-- url     : https://prove2.me/submissions/ef15c9e5-33fa-48e7-a39c-929059ca9ed5

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_ab.hex_fe.Thm_Formalism_L2_KerInert_MMOnb_int_of_isIntegral
import Theorems.hex_46.hex_0d.Thm_Formalism_L2_KerInert_MMOnb_bE_isIntegral
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_f5.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CS_s_sq
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution (D : D7) (w : 𝓞 D.host.K) (a b' : ℚ)
    (hw : (((w : D.host.K)) : D.host.E) = (a : D.host.E) + (b' : D.host.E) * D.host.sqd) :
    (∃ z : ℤ, 2 * a = z) ∧ (∃ z : ℤ, 2 * D.host.d * b' = z) := by
  have hI : IsIntegral ℤ (((w : D.host.K)) : D.host.E) := by
    have h0 : IsIntegral ℤ (w : D.host.K) := w.2
    exact h0.map (IsScalarTower.toAlgHom ℤ D.host.K D.host.E)
  have hc : IsIntegral ℤ (D.host.conj (((w : D.host.K)) : D.host.E)) :=
    hI.map ((D.host.conj : D.host.E →ₐ[ℚ] D.host.E).restrictScalars ℤ)
  have hb := bE_isIntegral D
  have hcw : D.host.conj (((w : D.host.K)) : D.host.E) =
      (a : D.host.E) - (b' : D.host.E) * D.host.sqd := by
    rw [hw, map_add, map_mul, map_ratCast, map_ratCast, G0.conj_b]; ring
  constructor
  · apply int_of_isIntegral D
    have e : ((2 * a : ℚ) : D.host.E) = (((w : D.host.K)) : D.host.E) + D.host.conj (((w : D.host.K)) : D.host.E) := by
      rw [hcw, hw]; push_cast; ring
    rw [e]; exact hI.add hc
  · apply int_of_isIntegral D
    have e : ((2 * D.host.d * b' : ℚ) : D.host.E) =
        -(D.host.sqd * (((w : D.host.K)) : D.host.E) +
          (-D.host.sqd) * D.host.conj (((w : D.host.K)) : D.host.E)) := by
      rw [hcw, hw]; push_cast
      linear_combination (2 * (b' : D.host.E)) * CS.s_sq D
    rw [e]; exact ((hb.mul hI).add (hb.neg.mul hc)).neg
end Formalism.L2.KerInert.MMOnb
