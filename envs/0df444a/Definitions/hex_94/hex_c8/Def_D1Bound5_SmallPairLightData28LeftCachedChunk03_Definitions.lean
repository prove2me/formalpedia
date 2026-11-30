-- Prove2me | Definitions.hex_94.hex_c8.Def_D1Bound5_SmallPairLightData28LeftCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData28LeftCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:30:34.496019+00:00
-- url     : https://prove2.me/theorems/94c80d34-e0d1-487c-a29a-0080f049abff
-- title:
--   Small Pair Light Data28Left Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared28.leftCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData28LeftCachedChunk03.lean, lines 7-129, SHA-256 d4f86606d0b211f7f92e6de2097552e8b30caead32a32ca415bdff4c5bd0d1cb. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_9b.hex_2f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_10c623cb91f603d9016e
import Definitions.hex_08.hex_92.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0d8abff46f795f48f688
import Definitions.hex_91.hex_f2.Def_D1Bound5_Prove2MeTransfer_cachedSlice_be62c4d8f890dad48de3
import Definitions.hex_49.hex_58.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a7374f74bb202134aa9e
import Definitions.hex_a1.hex_d7.Def_D1Bound5_Prove2MeTransfer_cachedSlice_77b11723e5a3fc8c7c5a
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_10c623cb91f603d9016e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0d8abff46f795f48f688 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_be62c4d8f890dad48de3 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a7374f74bb202134aa9e _root_.D1Bound5.Prove2MeTransfer.cachedSlice_77b11723e5a3fc8c7c5a))))

end D1Bound5.PairLightPrepared28
end


