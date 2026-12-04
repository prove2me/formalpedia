-- Prove2me | solution 1 for Formalism.MainNotions.Ext.firstGeometricCondition_of_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:18:00.783487+00:00
-- url     : https://prove2.me/submissions/ec63765d-2e91-44af-99d4-37bb55aa5a1e

import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_40.hex_0c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstKernelRemainderOfLevelRestrictionOfLinPtW
import Definitions.hex_49.hex_f3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetcutA
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_f4.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtPhDualWHolds
import Definitions.hex_87.hex_35.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ReadWHolds
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Theorems.hex_01.hex_16.Thm_Formalism_MainNotions_Ext_CutA_beConjOfNorm_holds
import Theorems.hex_1f.hex_f5.Thm_Formalism_MainNotions_Ext_CutA_beDiagG_holds
import Theorems.hex_86.hex_79.Thm_Formalism_MainNotions_Ext_CutA_gramIsoEq_holds
import Theorems.hex_84.hex_ac.Thm_Formalism_MainNotions_Ext_CutA_gramUnitEq_holds
import Theorems.hex_6b.hex_3b.Thm_Formalism_MainNotions_Ext_CutA_jetsHigh_holds
import Theorems.hex_16.hex_d8.Thm_Formalism_MainNotions_Ext_CutA_jetsOne_holds
import Theorems.hex_98.hex_a9.Thm_Formalism_MainNotions_Ext_CutA_jetsTwo_holds
import Theorems.hex_c4.hex_ad.Thm_Formalism_MainNotions_Ext_CutA_phDualOfGram_holds
import Theorems.hex_27.hex_d3.Thm_Formalism_MainNotions_Ext_CutA_phDual_of
import Theorems.hex_9a.hex_1f.Thm_Formalism_MainNotions_Ext_CutA_phGramG_holds
import Theorems.hex_1e.hex_a7.Thm_Formalism_MainNotions_Ext_CutA_phGram_of
import Theorems.hex_c7.hex_9b.Thm_Formalism_MainNotions_Ext_CutA_phIsotropic_of
import Theorems.hex_95.hex_f1.Thm_Formalism_MainNotions_Ext_CutA_phNormClosed_holds
import Theorems.hex_4c.hex_42.Thm_Formalism_MainNotions_Ext_CutA_phNormOfUnits_holds
import Theorems.hex_0c.hex_04.Thm_Formalism_MainNotions_Ext_CutA_phUnitary_of
import Theorems.hex_59.hex_08.Thm_Formalism_MainNotions_Ext_CutA_sDiffOfGram_holds
import Theorems.hex_27.hex_98.Thm_Formalism_MainNotions_Ext_CutA_sDiff_of
import Theorems.hex_f0.hex_8e.Thm_Formalism_MainNotions_Ext_CutA_splitZeroG_holds
import Theorems.hex_f0.hex_0b.Thm_Formalism_MainNotions_Ext_addInt_holds
import Theorems.hex_b2.hex_cc.Thm_Formalism_MainNotions_Ext_beBiadd_of_cube
import Theorems.hex_78.hex_5c.Thm_Formalism_MainNotions_Ext_stmt_endIntW_holds
import Theorems.hex_b3.hex_96.Thm_P2M_Formalism_MainNotions_Ext_CutA_beConj_of__b2ab881f11ba
import Theorems.hex_7c.hex_08.Thm_P2M_Formalism_MainNotions_Ext_CutA_beDiag_of__277d90bcaa35
import Theorems.hex_d4.hex_61.Thm_P2M_Formalism_MainNotions_Ext_CutA_jetsPh_of__7d199ec41c8a
import Theorems.hex_5e.hex_64.Thm_P2M_Formalism_MainNotions_Ext_CutA_phNorm_of__620e6ee6a766
import Theorems.hex_93.hex_39.Thm_P2M_Formalism_MainNotions_Ext_CutA_splitZero_of__e05cf770f73f
import Theorems.hex_66.hex_a7.Thm_PI_UnitaryGroupMassFormula_PhGram_phGram_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.GL3r7 Formalism.MainNotions.Ext.CutA
namespace Formalism.MainNotions.Ext
theorem _root_.solution (D : D7) (hc : cube D) (he : endInt D) (hOK : PhNormOK D) :
    beBiadd D ∧ phNorm D ∧ beConj D ∧ beDiag D ∧ jetsPh D ∧ PhGram D ∧ PhUnitary D ∧ PhIsotropic D ∧ PhDual D ∧ SDiff D ∧
      endIntW D ∧ splitZero D := by
  have ha := addInt_holds D
  have hB := beBiadd_of_cube D hc
  have hn := phNorm_of' phNormOfUnits_holds phNormClosed_holds D hOK he ha hB
  have hb := beConj_of' beConjOfNorm_holds D he ha hn hB
  have hG := phGram_of phGramG_holds D he ha hn hb hB
  exact ⟨hB, hn, hb, beDiag_of' beDiagG_holds D he ha hn hb hB, jetsPh_of' jetsHigh_holds jetsOne_holds jetsTwo_holds D hc hn hb, hG,
    phUnitary_of gramUnitEq_holds D hG, phIsotropic_of gramIsoEq_holds D hG, phDual_of phDualOfGram_holds D hG,
    sDiff_of sDiffOfGram_holds D hG hb, stmt_endIntW_holds D he, splitZero_of' splitZeroG_holds D he ha hn hb hB⟩
end Formalism.MainNotions.Ext
