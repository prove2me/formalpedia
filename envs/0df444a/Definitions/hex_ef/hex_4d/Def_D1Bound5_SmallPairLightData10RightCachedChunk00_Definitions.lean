-- Prove2me | Definitions.hex_ef.hex_4d.Def_D1Bound5_SmallPairLightData10RightCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData10RightCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:59:24.446983+00:00
-- url     : https://prove2.me/theorems/ef4df655-fd3f-4c2b-bfeb-5d2d6897e934
-- title:
--   Small Pair Light Data10Right Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared10.rightCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData10RightCachedChunk00.lean, lines 8-109, SHA-256 ce9459ef7513cd696f17f88b701047159413e569558ee4375ac02ed3f7b612e5. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_67.hex_11.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b5c0d76af5a215e4a353
import Definitions.hex_a7.hex_9d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7b49c086dd77127b3067
import Definitions.hex_04.hex_90.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f141487dcdbc98b5ee53
import Definitions.hex_d4.hex_3f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0bfdace73c4e9caa2ada
import Definitions.hex_21.hex_71.Def_D1Bound5_Prove2MeTransfer_cachedSlice_986f4fcd76f9437f30b0
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared10
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def rightCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b5c0d76af5a215e4a353 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7b49c086dd77127b3067 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f141487dcdbc98b5ee53 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0bfdace73c4e9caa2ada _root_.D1Bound5.Prove2MeTransfer.cachedSlice_986f4fcd76f9437f30b0))))

end D1Bound5.PairLightPrepared10
end


