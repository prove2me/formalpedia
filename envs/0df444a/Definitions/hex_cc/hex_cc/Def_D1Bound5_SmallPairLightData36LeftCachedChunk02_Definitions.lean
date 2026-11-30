-- Prove2me | Definitions.hex_cc.hex_cc.Def_D1Bound5_SmallPairLightData36LeftCachedChunk02_Definitions
-- name    : D1Bound5_SmallPairLightData36LeftCachedChunk02_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:06:20.523325+00:00
-- url     : https://prove2.me/theorems/cccc9b98-f0bc-4f07-bf55-e59001518978
-- title:
--   Small Pair Light Data36Left Cached Chunk02
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared36.leftCachedChunk02`.
-- source:
--   D1Bound5/SmallPairLightData36LeftCachedChunk02.lean, lines 7-129, SHA-256 c005c9eff105134aa9dbb5c11c331a59b629bcb4befceaa853b6eb1eb3f188d4. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_1c.hex_f6.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8382ac6621eb47882564
import Definitions.hex_6f.hex_9e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_24b40a5a05eae45c4ac9
import Definitions.hex_b4.hex_88.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b378ff9ab0f0d5f98ccc
import Definitions.hex_04.hex_46.Def_D1Bound5_Prove2MeTransfer_cachedSlice_1d3d718a7ab925005be4
import Definitions.hex_01.hex_02.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ce67fd0d62a34090a9bc
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk02 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8382ac6621eb47882564 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_24b40a5a05eae45c4ac9 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b378ff9ab0f0d5f98ccc (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_1d3d718a7ab925005be4 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ce67fd0d62a34090a9bc))))

end D1Bound5.PairLightPrepared36
end


