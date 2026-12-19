-- Prove2me | solution 1 for CrystallineSemistableComparison.crystallineComparison.endEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:22:23.809125+00:00
-- url     : https://prove2.me/submissions/2c7ea7b9-0bb6-4304-865f-b49b85f19f26

import Definitions.hex_b5.hex_79.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_TUnit
import Definitions.hex_4f.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmoothOfP
import Definitions.hex_43.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_EndExOf
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_92.hex_41.Thm_CrystallineSemistableComparison_Adic_IsSys_compat
import Theorems.hex_e5.hex_ed.Thm_CrystallineSemistableComparison_B_compat
import Theorems.hex_fe.hex_7b.Thm_CrystallineSemistableComparison_B_compatH
import Theorems.hex_06.hex_a1.Thm_CrystallineSemistableComparison_B_main
import Theorems.hex_af.hex_68.Thm_CrystallineSemistableComparison_RelDim_uniq
import Theorems.hex_ec.hex_a3.Thm_CrystallineSemistableComparison_chapters_of
import Theorems.hex_7d.hex_96.Thm_CrystallineSemistableComparison_facts
import Theorems.hex_b9.hex_e4.Thm_CrystallineSemistableComparison_glueB
import Theorems.hex_e6.hex_f4.Thm_CrystallineSemistableComparison_glueL
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c1.hex_c1.Thm_GlobalTheory_CompanionTheory_BaseAcris_main
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_CompanionTheory_ContFn_main
import Theorems.hex_34.hex_80.Thm_GlobalTheory_CompanionTheory_ContUniv_main
import Theorems.hex_44.hex_9e.Thm_GlobalTheory_CompanionTheory_CrisCmp_main
import Theorems.hex_d6.hex_cc.Thm_GlobalTheory_CompanionTheory_DescTest_main
import Theorems.hex_c1.hex_e9.Thm_GlobalTheory_CompanionTheory_FUntwPf_main
import Theorems.hex_33.hex_80.Thm_GlobalTheory_CompanionTheory_FilMul_main
import Theorems.hex_df.hex_a2.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_main
import Theorems.hex_76.hex_91.Thm_GlobalTheory_CompanionTheory_KummerPrimitive_main
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_CompanionTheory_LocAic_main
import Theorems.hex_42.hex_21.Thm_GlobalTheory_CompanionTheory_PDAcyc_main
import Theorems.hex_b6.hex_32.Thm_GlobalTheory_CompanionTheory_PerfFil_Expand_main
import Theorems.hex_74.hex_eb.Thm_GlobalTheory_CompanionTheory_ReesBasis_main
import Theorems.hex_bd.hex_a0.Thm_GlobalTheory_CompanionTheory_ReesDown_main
import Theorems.hex_c0.hex_df.Thm_GlobalTheory_CompanionTheory_ReesUp_main
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_SecRules_main
import Theorems.hex_17.hex_fd.Thm_GlobalTheory_CompanionTheory_TensCompl_main
import Theorems.hex_d1.hex_b9.Thm_GlobalTheory_CompanionTheory_TensOne_main
import Theorems.hex_88.hex_dd.Thm_GlobalTheory_CompanionTheory_ThetaEx_main
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_CompanionTheory_ThickHom_main
import Theorems.hex_17.hex_f4.Thm_GlobalTheory_CompanionTheory_ThickLine_main
import Theorems.hex_34.hex_e1.Thm_GlobalTheory_CompanionTheory_TowerNI_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_75.hex_6a.Thm_GlobalTheory_EtC_CupAssoc_main
import Theorems.hex_22.hex_83.Thm_GlobalTheory_EtC_CupGen_main
import Theorems.hex_77.hex_f1.Thm_GlobalTheory_EtC_SubSub_main
import Theorems.hex_62.hex_bc.Thm_GlobalTheory_EtC_TensLocBij_main
import Theorems.hex_68.hex_03.Thm_GlobalTheory_EtC_TwPairUniq_main
import Theorems.hex_90.hex_a8.Thm_GlobalTheory_EtC_ZcFun_main
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_EtC_flatExtAcyc_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_23.hex_0a.Thm_GlobalTheory_PolynomialNormBound_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_Pst_NoLogTheta_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_23.hex_1d.Thm_UpperTheory_Reformulated_B_Yra7_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison
namespace CrystallineSemistableComparison.crystallineComparison
theorem _root_.solution (hP : BocksteinBaseChangeP) : EndEx := fun hI l _ K _ =>
  have hC : Chapters := chapters_of hP
  (hP l K).elim fun Amp hA => (hC.et l K).elim fun e he =>
    (glueB l K Amp (hC.main l) (hC.compat l) (hC.c1 l)).elim fun β _ =>
      ⟨Amp, e, GlueE.emap Amp e he, he, facts l K, hI l K,
        glueL l K Amp (hC.compatH l) (hC.rin l) hC.uniq hA.1 hA.2.1, ⟨β⟩, hA.2.2.1, fun _ _ _ _ _ => rfl⟩
end CrystallineSemistableComparison.crystallineComparison
