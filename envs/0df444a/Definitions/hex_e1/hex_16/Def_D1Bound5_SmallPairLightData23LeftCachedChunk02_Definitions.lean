-- Prove2me | Definitions.hex_e1.hex_16.Def_D1Bound5_SmallPairLightData23LeftCachedChunk02_Definitions
-- name    : D1Bound5_SmallPairLightData23LeftCachedChunk02_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:46:28.933004+00:00
-- url     : https://prove2.me/theorems/e116aea3-251b-47c7-9ff3-16f92b320d08
-- title:
--   Small Pair Light Data23Left Cached Chunk02
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared23.leftCachedChunk02`.
-- source:
--   D1Bound5/SmallPairLightData23LeftCachedChunk02.lean, lines 7-129, SHA-256 04df69b2c0ba4db313744633686a7f343ac59bcac59fa3c0447e1505964eca85. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_a8.hex_79.Def_D1Bound5_Prove2MeTransfer_cachedSlice_66c604e3bdb2b4eba107
import Definitions.hex_df.hex_a7.Def_D1Bound5_Prove2MeTransfer_cachedSlice_20341c2def2a31dfc788
import Definitions.hex_54.hex_73.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6557f3f8c10620239c3d
import Definitions.hex_99.hex_7c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_70b397f7ac7b63bd34ac
import Definitions.hex_33.hex_a0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7dba66800f7608cbe64d
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared23
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk02 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_66c604e3bdb2b4eba107 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_20341c2def2a31dfc788 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6557f3f8c10620239c3d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_70b397f7ac7b63bd34ac _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7dba66800f7608cbe64d))))

end D1Bound5.PairLightPrepared23
end


