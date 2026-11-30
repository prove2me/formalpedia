-- Prove2me | Definitions.hex_a0.hex_61.Def_D1Bound5_SmallPairLightData21RightCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData21RightCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:16:07.071236+00:00
-- url     : https://prove2.me/theorems/a061e755-889e-4fae-a06f-251d62ca7a7e
-- title:
--   Small Pair Light Data21Right Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared21.rightCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData21RightCachedChunk03.lean, lines 7-129, SHA-256 f1df0805869b2a6ac48775dfce0032061bbc87c5f360c6190bea08945d8370ca. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_59.hex_4a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e29f704efd85b1f43d98
import Definitions.hex_a7.hex_bf.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e39889a786321797cfe3
import Definitions.hex_96.hex_5a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_db097af1684f26467765
import Definitions.hex_f2.hex_78.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c8063e07247c8602d97b
import Definitions.hex_7f.hex_0f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8d6449c15f010207e528
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e29f704efd85b1f43d98 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e39889a786321797cfe3 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_db097af1684f26467765 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c8063e07247c8602d97b _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8d6449c15f010207e528))))

end D1Bound5.PairLightPrepared21
end


