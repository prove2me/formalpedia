-- Prove2me | Definitions.hex_7b.hex_11.Def_D1Bound5_SmallPairLightData15LeftCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData15LeftCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:06:21.646993+00:00
-- url     : https://prove2.me/theorems/7b11fe8a-fee3-4bc8-b936-a39999540194
-- title:
--   Small Pair Light Data15Left Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared15.leftCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData15LeftCachedChunk00.lean, lines 7-129, SHA-256 e54b0b41e1bae0b3c3de92fd3dae55a77c8276535057bb5ff7e3183ae8d937b7. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_a1.hex_5b.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8e4697355e6c5fe01038
import Definitions.hex_05.hex_3b.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7fc407d47185cd89419d
import Definitions.hex_4d.hex_27.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b1c933422cb1e94e85ab
import Definitions.hex_9a.hex_03.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f9d9cd5cd6075f903198
import Definitions.hex_aa.hex_54.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3f9c803dab03d1ca00ec
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8e4697355e6c5fe01038 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7fc407d47185cd89419d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b1c933422cb1e94e85ab (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f9d9cd5cd6075f903198 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3f9c803dab03d1ca00ec))))

end D1Bound5.PairLightPrepared15
end


