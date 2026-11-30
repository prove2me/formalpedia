-- Prove2me | Definitions.hex_62.hex_b6.Def_D1Bound5_SmallPairLightData6LeftCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData6LeftCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:32:07.770195+00:00
-- url     : https://prove2.me/theorems/62b673bc-5087-4417-8b40-48d2f6e77999
-- title:
--   Small Pair Light Data6Left Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared6.leftCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData6LeftCachedChunk00.lean, lines 8-109, SHA-256 cab56946291fd6ee9246108f087a8c2d3967c1d2aa0a43d92e8828712c6e1ac4. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_77.hex_99.Def_D1Bound5_Prove2MeTransfer_cachedSlice_127768362daf9ef58288
import Definitions.hex_fe.hex_b1.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f873f4456930819a38ae
import Definitions.hex_1a.hex_f0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c269499f9136f495f51c
import Definitions.hex_ee.hex_27.Def_D1Bound5_Prove2MeTransfer_cachedSlice_19dc7b164c4274c9913b
import Definitions.hex_95.hex_2e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_eaeb77f586f29f8a7b3f
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def leftCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_127768362daf9ef58288 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f873f4456930819a38ae (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c269499f9136f495f51c (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_19dc7b164c4274c9913b _root_.D1Bound5.Prove2MeTransfer.cachedSlice_eaeb77f586f29f8a7b3f))))

end D1Bound5.PairLightPrepared6
end


