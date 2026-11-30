-- Prove2me | Definitions.hex_9f.hex_de.Def_D1Bound5_SmallPairLightData15RightCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData15RightCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:11:34.556235+00:00
-- url     : https://prove2.me/theorems/9fde402e-648d-41f0-b8a5-6f9f22ac6dcd
-- title:
--   Small Pair Light Data15Right Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared15.rightCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData15RightCachedChunk00.lean, lines 7-129, SHA-256 ddae6b3a1efd6abd9f5ddfd633069a40041ee90e3fc86328b446d541ec810ca8. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_d0.hex_e5.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6b314fc775d781762a57
import Definitions.hex_95.hex_f8.Def_D1Bound5_Prove2MeTransfer_cachedSlice_10971de310a8179ab7f2
import Definitions.hex_94.hex_b3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7b2392478a5432952db8
import Definitions.hex_9b.hex_88.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4dce7c8a008d12ece9ed
import Definitions.hex_f1.hex_4e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3e19dc01044bae053df1
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6b314fc775d781762a57 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_10971de310a8179ab7f2 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7b2392478a5432952db8 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4dce7c8a008d12ece9ed _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3e19dc01044bae053df1))))

end D1Bound5.PairLightPrepared15
end


