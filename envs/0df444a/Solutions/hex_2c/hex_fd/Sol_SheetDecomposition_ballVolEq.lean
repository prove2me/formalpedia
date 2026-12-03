-- Prove2me | solution 1 for SheetDecomposition.ballVolEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:50:05.077151+00:00
-- url     : https://prove2.me/submissions/3b770c85-7a79-47ed-9b0d-5a935b5422cc

import Definitions.hex_14.hex_46.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolMoeb
import Definitions.hex_a6.hex_8f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolStdZ
import Definitions.hex_58.hex_38.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolModel
import Definitions.hex_32.hex_54.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolArith
import Definitions.hex_41.hex_a0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolLevel
import Definitions.hex_c4.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolFam
import Definitions.hex_37.hex_80.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolRed
import Definitions.hex_bd.hex_74.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVol
import Theorems.hex_af.hex_e1.Thm_SheetDecomposition_famVol
import Theorems.hex_12.hex_3a.Thm_SheetDecomposition_ballVolEq_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SheetDecomposition
namespace SheetDecomposition
theorem _root_.solution : BallVolEq := ballVolEq_of famVol
end SheetDecomposition
