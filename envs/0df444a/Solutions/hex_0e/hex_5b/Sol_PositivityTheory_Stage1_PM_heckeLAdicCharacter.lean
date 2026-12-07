-- Prove2me | solution 1 for PositivityTheory.Stage1.PM.heckeLAdicCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:30:23.319253+00:00
-- url     : https://prove2.me/submissions/4e3b5a81-89af-4662-937c-3800f0787929

import Definitions.hex_a5.hex_20.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_IsOpenQuotientMapArt0
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_38.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalIdealSt
import Definitions.hex_9d.hex_18.Def_Development_WeilBound_CoreStatements_StandardPublishedResults_StandardTheoremStatements_GlobalArtinReciprocity
import Theorems.hex_b0.hex_ea.Thm_CompanionTheory_FamInh_globalArtin
import Theorems.hex_89.hex_85.Thm_GlobalTheory_Published_GlobalArtinReciprocity_heckeLAdicCharacter
import Theorems.hex_0f.hex_95.Thm_GlobalTheory_Published_HeckeLAdicCharacter_globalArtin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Stage1 PositivityTheory.Stage1.PM
namespace PositivityTheory.Stage1.PM
theorem _root_.solution : GlobalTheory.Published.HeckeLAdicCharacter :=
  GlobalTheory.Published.GlobalArtinReciprocity.heckeLAdicCharacter CompanionTheory.FamInh.globalArtin
end PositivityTheory.Stage1.PM
