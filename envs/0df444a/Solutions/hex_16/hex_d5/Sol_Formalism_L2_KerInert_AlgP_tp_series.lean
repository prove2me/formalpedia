-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.tp_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:12:02.428063+00:00
-- url     : https://prove2.me/submissions/123791d3-523d-4309-a48b-c07fb3d25646

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_ac.hex_99.Thm_Formalism_L2_KerInert_AlgP_sg_analytic
import Theorems.hex_42.hex_46.Thm_Formalism_L2_KerInert_AlgP_ev_add_notMem
import Theorems.hex_d3.hex_c1.Thm_Formalism_L2_KerInert_AlgP_wp_analytic
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_a0.hex_0c.Thm_Formalism_FG_InvIntVAux_Low_mono
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_6b.hex_b8.Thm_Formalism_L2_Th1_F_Taylor_taylor0_add
import Theorems.hex_06.hex_cc.Thm_Formalism_L2_Th1_F_Taylor_taylor0_congr
import Theorems.hex_c0.hex_9a.Thm_Formalism_L2_Th1_F_Taylor_taylor0_const
import Theorems.hex_62.hex_32.Thm_Formalism_L2_Th1_F_Taylor_taylor0_mul
import Theorems.hex_3c.hex_0b.Thm_Formalism_L2_Th1_F_Universal_IsU_add
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_97.hex_8b.Thm_Formalism_L2_Th1_F_translateProduct
import Theorems.hex_64.hex_3f.Thm_Formalism_LT_CoeffP_Bd_mono
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_28.hex_bc.Thm_Formalism_LT_InvIntP_Low_mono
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_3c.hex_85.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_add
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_b6.hex_41.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_add
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_ef.hex_3e.Thm_ReciprocityTheory_ChartRestriction_L1_HasT_add
import Theorems.hex_d7.hex_fc.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_add
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_e0.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_LeadAt_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) (P Q : ℂ) (hQ : Q ∉ L.lattice) (hP : P ∉ L.lattice) :
    taylor0 (opU L (P + Q) (sgStar L)) * taylor0 (opU L (P - Q) (sgStar L)) =
      PowerSeries.C (opU L Q (sgStar L) 0 ^ 2) * ((PowerSeries.C (L.weierstrassP Q) +
        PowerSeries.C (-1 : ℂ) * taylor0 (fun z => L.weierstrassP (z + P))) *
          (taylor0 (opU L P (sgStar L)) * taylor0 (opU L P (sgStar L)))) := by
  have hA : ∀ u, AnalyticAt ℂ (opU L u (sgStar L)) 0 := fun u => sg_analytic L u 0 (Set.mem_univ _)
  have hw := wp_analytic L hP
  have e1 := Taylor.taylor0_mul (hA (P + Q)) (hA (P - Q))
  have e2 := Taylor.taylor0_mul (hA P) (hA P)
  have a3 : AnalyticAt ℂ (fun z => (-1 : ℂ) * L.weierstrassP (z + P)) 0 := analyticAt_const.mul hw
  have e3 : taylor0 (fun z => (-1 : ℂ) * L.weierstrassP (z + P)) =
      PowerSeries.C (-1 : ℂ) * taylor0 (fun z => L.weierstrassP (z + P)) := by
    rw [Taylor.taylor0_mul (f := fun _ => (-1 : ℂ)) (g := fun z => L.weierstrassP (z + P)) analyticAt_const hw,
      Taylor.taylor0_const]
  have a4 : AnalyticAt ℂ (fun z => L.weierstrassP Q + (-1 : ℂ) * L.weierstrassP (z + P)) 0 := analyticAt_const.add a3
  have e4 : taylor0 (fun z => L.weierstrassP Q + (-1 : ℂ) * L.weierstrassP (z + P)) =
      PowerSeries.C (L.weierstrassP Q) + PowerSeries.C (-1 : ℂ) * taylor0 (fun z => L.weierstrassP (z + P)) := by
    rw [Taylor.taylor0_add (f := fun _ => L.weierstrassP Q) (g := fun z => (-1 : ℂ) * L.weierstrassP (z + P))
      analyticAt_const a3, Taylor.taylor0_const, e3]
  have a2 : AnalyticAt ℂ (fun z => opU L P (sgStar L) z * opU L P (sgStar L) z) 0 := (hA P).mul (hA P)
  have a5 : AnalyticAt ℂ (fun z => (L.weierstrassP Q + (-1 : ℂ) * L.weierstrassP (z + P)) *
      (opU L P (sgStar L) z * opU L P (sgStar L) z)) 0 := a4.mul a2
  have e5 : taylor0 (fun z => (L.weierstrassP Q + (-1 : ℂ) * L.weierstrassP (z + P)) *
      (opU L P (sgStar L) z * opU L P (sgStar L) z)) =
      (PowerSeries.C (L.weierstrassP Q) + PowerSeries.C (-1 : ℂ) * taylor0 (fun z => L.weierstrassP (z + P))) *
        (taylor0 (opU L P (sgStar L)) * taylor0 (opU L P (sgStar L))) := by
    rw [Taylor.taylor0_mul (f := fun z => L.weierstrassP Q + (-1 : ℂ) * L.weierstrassP (z + P))
      (g := fun z => opU L P (sgStar L) z * opU L P (sgStar L) z) a4 a2, e4, e2]
  have e6 : taylor0 (fun z => opU L Q (sgStar L) 0 ^ 2 * ((L.weierstrassP Q + (-1 : ℂ) * L.weierstrassP (z + P)) *
      (opU L P (sgStar L) z * opU L P (sgStar L) z))) =
      PowerSeries.C (opU L Q (sgStar L) 0 ^ 2) * ((PowerSeries.C (L.weierstrassP Q) +
        PowerSeries.C (-1 : ℂ) * taylor0 (fun z => L.weierstrassP (z + P))) *
          (taylor0 (opU L P (sgStar L)) * taylor0 (opU L P (sgStar L)))) := by
    rw [Taylor.taylor0_mul (f := fun _ => opU L Q (sgStar L) 0 ^ 2)
      (g := fun z => (L.weierstrassP Q + (-1 : ℂ) * L.weierstrassP (z + P)) *
        (opU L P (sgStar L) z * opU L P (sgStar L) z)) analyticAt_const a5, Taylor.taylor0_const, e5]
  rw [← e1, ← e6]
  refine Taylor.taylor0_congr ((ev_add_notMem L hP).mono fun z hz => ?_)
  have h := translateProduct L P Q z hQ hz
  linear_combination h
end Formalism.L2.KerInert.AlgP
