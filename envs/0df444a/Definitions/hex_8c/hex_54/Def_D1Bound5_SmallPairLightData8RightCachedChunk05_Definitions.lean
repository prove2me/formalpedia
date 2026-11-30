-- Prove2me | Definitions.hex_8c.hex_54.Def_D1Bound5_SmallPairLightData8RightCachedChunk05_Definitions
-- name    : D1Bound5_SmallPairLightData8RightCachedChunk05_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:07:57.337+00:00
-- url     : https://prove2.me/theorems/8c54e958-cf37-414d-ac51-53b9c793f9b4
-- title:
--   Small Pair Light Data8Right Cached Chunk05
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared8.rightCachedChunk05`.
-- source:
--   D1Bound5/SmallPairLightData8RightCachedChunk05.lean, lines 8-109, SHA-256 2f5564be4cf2d85fe168b90dd88e2276f128a78917c5eeea6c0222b8b101b3af. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_18.hex_63.Def_D1Bound5_Prove2MeTransfer_cachedSlice_baafe448605558f525bf
import Definitions.hex_f2.hex_20.Def_D1Bound5_Prove2MeTransfer_cachedSlice_2d9b7cbea48751890690
import Definitions.hex_7a.hex_86.Def_D1Bound5_Prove2MeTransfer_cachedSlice_41920a9e1ffc04ac3405
import Definitions.hex_ba.hex_1f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6445a02351d10de4d0aa
import Definitions.hex_95.hex_7e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_94ac066c49c6a970637e
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def rightCachedChunk05 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_baafe448605558f525bf (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_2d9b7cbea48751890690 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_41920a9e1ffc04ac3405 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6445a02351d10de4d0aa _root_.D1Bound5.Prove2MeTransfer.cachedSlice_94ac066c49c6a970637e))))

end D1Bound5.PairLightPrepared8
end


