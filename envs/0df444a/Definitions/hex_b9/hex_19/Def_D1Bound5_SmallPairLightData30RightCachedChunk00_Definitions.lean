-- Prove2me | Definitions.hex_b9.hex_19.Def_D1Bound5_SmallPairLightData30RightCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData30RightCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:04:21.672552+00:00
-- url     : https://prove2.me/theorems/b919998e-e666-45cb-ae8d-9e46122801a1
-- title:
--   Small Pair Light Data30Right Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared30.rightCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData30RightCachedChunk00.lean, lines 7-129, SHA-256 07a958afb3077dc5d690a87f60e1787097dfbea6fe26c7e302b67dc6a2fa1454. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_6c.hex_f7.Def_D1Bound5_Prove2MeTransfer_cachedSlice_2c73f395a32cbef1386f
import Definitions.hex_08.hex_4c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ac2bf6b9093c7d5e2ca8
import Definitions.hex_c8.hex_8f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_9028030b06dad145f3e0
import Definitions.hex_8f.hex_32.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d6befab318fd7e4323ed
import Definitions.hex_9a.hex_90.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a7e7d6289a18f65eabc5
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_2c73f395a32cbef1386f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ac2bf6b9093c7d5e2ca8 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_9028030b06dad145f3e0 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d6befab318fd7e4323ed _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a7e7d6289a18f65eabc5))))

end D1Bound5.PairLightPrepared30
end


