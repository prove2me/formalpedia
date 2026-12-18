-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_F_MatchAll_matchLMUnit__b055e67c4e94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:02:25.396365+00:00
-- url     : https://prove2.me/submissions/a08b489c-1d2d-4b62-854c-65bee458f4f4

import Definitions.hex_05.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_MatchAll
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceSubgroupIndicatorWeight
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Definitions.hex_8a.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_HM2
import Theorems.hex_64.hex_16.Thm_PositivityTheory_Rg_BcB_F_MatchAll_hM3
import Theorems.hex_ad.hex_03.Thm_PositivityTheory_Rg_BcB_F_MatchAll_hM1
import Theorems.hex_08.hex_b7.Thm_PositivityTheory_Rg_BcB_F_MatchAll_matchLMUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.MatchAll
open PositivityTheory.Rg.Bc.ArchbcB.B
namespace PositivityTheory.Rg.BcB.F.MatchAll
theorem _root_.solution : MLM.MatchLMUnit := matchLMUnit hM1 hM3
end PositivityTheory.Rg.BcB.F.MatchAll
