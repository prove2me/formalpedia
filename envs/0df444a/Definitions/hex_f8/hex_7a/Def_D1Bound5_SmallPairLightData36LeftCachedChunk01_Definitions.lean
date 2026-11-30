-- Prove2me | Definitions.hex_f8.hex_7a.Def_D1Bound5_SmallPairLightData36LeftCachedChunk01_Definitions
-- name    : D1Bound5_SmallPairLightData36LeftCachedChunk01_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:44:55.669254+00:00
-- url     : https://prove2.me/theorems/f87a07a5-9b39-4e4a-8b30-5595e83899f5
-- title:
--   Small Pair Light Data36Left Cached Chunk01
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared36.leftCachedChunk01`.
-- source:
--   D1Bound5/SmallPairLightData36LeftCachedChunk01.lean, lines 7-129, SHA-256 31c4eecf6ecbee1fdb42fc9625dc8bb9b81a19b8c0cbf7ea00c7c0f968328eb1. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_00.hex_cc.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c760862c80a81608c836
import Definitions.hex_da.hex_47.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a10924fdf3996e5bc246
import Definitions.hex_31.hex_6c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3f0db1c3ea7739c97dea
import Definitions.hex_57.hex_b5.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3cc1f108a5fee4a89bc8
import Definitions.hex_be.hex_02.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d996166bfcf02be0706a
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk01 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c760862c80a81608c836 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a10924fdf3996e5bc246 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3f0db1c3ea7739c97dea (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3cc1f108a5fee4a89bc8 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d996166bfcf02be0706a))))

end D1Bound5.PairLightPrepared36
end


