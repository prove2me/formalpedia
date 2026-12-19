-- Prove2me | solution 1 for GlobalTheory.SnFam.familyRowWeightSumUnfoldingIdentity_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:17:06.487063+00:00
-- url     : https://prove2.me/submissions/ddbddc4f-6410-4728-9e5e-7e015df8e673

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_78.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnfoldingIdentityMatchedFamilyClosedTermsStatement
import Definitions.hex_6d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericGenericTermsClosedUnderLocalUnitaryStatement
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPairStatement
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAtBasePointOfFramesStatement
import Definitions.hex_e2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyRowWeightSumUnfoldingIdentityProof
import Theorems.hex_ed.hex_30.Thm_GlobalTheory_SnFam_setQ_locClosed
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_6b.hex_3f.Thm_GlobalTheory_T_unfolding_identity_matched_family_closed_terms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.FamDefs Formalism.MainNotions.S.LocNG
open GlobalTheory GlobalTheory.SnFam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SnFam
theorem _root_.solution : FamilyWeightSumUnfoldingIdentity := by
  intro Cg cb Cw cT CT C0
  refine ⟨0, 0, ?_⟩
  intro C' Cl _ _ D large₂ X Y u u' _ K S TS cls hF γ _ Fm hT
  obtain ⟨hTS, hCR, -⟩ := hF
  subst hTS
  exact GlobalTheory.T.unfolding_identity_matched_family_closed_terms D X Y u u' _ cls hCR
    (fun F F' w hw hG FP hB => setQ_locClosed Y u u' S F F' w hw hG FP hB) γ Fm hT
end GlobalTheory.SnFam
