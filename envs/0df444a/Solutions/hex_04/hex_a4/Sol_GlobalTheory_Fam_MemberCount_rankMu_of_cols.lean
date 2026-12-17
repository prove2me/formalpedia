-- Prove2me | solution 1 for GlobalTheory.Fam.MemberCount.rankMu_of_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:06:17.356111+00:00
-- url     : https://prove2.me/submissions/e3a8d554-09b7-450d-babe-9fddedbba646

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_a0.hex_80.Def_Formalism_PeriodIntegrals_WeylProd
import Definitions.hex_84.hex_f6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylProd
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_e4.hex_37.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwRankTies
import Definitions.hex_26.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassNumberAll
import Definitions.hex_10.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstTypePrimeLargeOfRecord
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RankConditionAllMembers
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_48.hex_e6.Thm_Formalism_FourierDecayAlt_P_S6x5_finrank_eq
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_2c.hex_91.Thm_Formalism_L2_SG_Pf_AlTieFD_finrank_eq
import Theorems.hex_d3.hex_cd.Thm_Formalism_L2_SG_Pf_RedBasicsPf_finrank_eq
import Theorems.hex_b7.hex_cb.Thm_Formalism_MainNotions_Ext_Lw_mu0Tie_of_sym
import Theorems.hex_22.hex_e6.Thm_Formalism_MainNotions_Ext_Lw_splitsF_T_all
import Theorems.hex_44.hex_34.Thm_Formalism_MainNotions_Ext_Lw_splitsF_g_all
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_34.hex_f1.Thm_Formalism_MainNotions_Gaps_T0_SumDat_Ok_d0
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_d9.hex_45.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_rankFormula_of_classNumber
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_ad.hex_d3.Thm_GlobalTheory_ColClassNumber_classNumber_all
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_6c.hex_c2.Thm_GlobalTheory_IsLatticeEmb_finrank_eq
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_89.hex_83.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_finrank_eq
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq
import Theorems.hex_b3.hex_d7.Thm_GlobalTheory_first_type_prime_large_of_record


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.MemberCount
namespace GlobalTheory.Fam.MemberCount
theorem _root_.solution (D : D7) (Lv : LevelData D) (C : Formalism.L2.Forms.ColsTiedSym D) (hDu : StandardLattice.FactDuStar D)
    (u : D.what₂.Word) : GlobalTheory.Core.Rk.RankMu D u := by
  have h4 := Formalism.MainNotions.StandardLattice.HarishChandraReduction.rankFormula_of_classNumber D Lv (GlobalTheory.ColClassNumber.classNumber_all D Lv)
  have hr := h4 (GlobalTheory.first_type_prime_large_of_record D) (Formalism.MainNotions.Ext.Lw.splitsF_g_all D) u
    (Formalism.MainNotions.Ext.Lw.splitsF_T_all D u) (Formalism.MainNotions.Ext.Lw.mu0Tie_of_sym C u)
  have hfin : Module.finrank ℂ (D.s.Cu u) = Module.finrank ℂ (D.mem u).A.Mu0 := (D.s_Cu u).finrank_eq
  unfold GlobalTheory.Core.Rk.RankMu GlobalTheory.Core.Rk.d0
  rw [hfin, hDu u]
  exact hr
end GlobalTheory.Fam.MemberCount
