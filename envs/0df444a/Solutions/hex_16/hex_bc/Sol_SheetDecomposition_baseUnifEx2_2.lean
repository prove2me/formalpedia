-- Prove2me | solution 2 for SheetDecomposition.baseUnifEx2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:00:09.175194+00:00
-- url     : https://prove2.me/submissions/475ed01d-2464-42b1-a451-50692f555a20

import Definitions.hex_b7.hex_24.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifAsm
import Definitions.hex_11.hex_9b.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifConj
import Definitions.hex_8e.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifCoord
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_58.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnif
import Theorems.hex_e2.hex_dc.Thm_SheetDecomposition_baseUnifEx2_of
import Theorems.hex_e4.hex_66.Thm_SheetDecomposition_holCoord
import Theorems.hex_27.hex_df.Thm_SheetDecomposition_kUnifConj
import Theorems.hex_ab.hex_52.Thm_SheetDecomposition_vecOfPeriods_of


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
theorem _root_.solution : BaseUnifEx2 := baseUnifEx2_of (vecOfPeriods_of holCoord) kUnifConj
end SheetDecomposition
