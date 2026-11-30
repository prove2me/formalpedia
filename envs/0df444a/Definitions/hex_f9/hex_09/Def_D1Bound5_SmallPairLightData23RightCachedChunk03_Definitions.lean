-- Prove2me | Definitions.hex_f9.hex_09.Def_D1Bound5_SmallPairLightData23RightCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData23RightCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:31:07.611059+00:00
-- url     : https://prove2.me/theorems/f9091286-71b1-43ea-95cd-610a87f859a4
-- title:
--   Small Pair Light Data23Right Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared23.rightCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData23RightCachedChunk03.lean, lines 7-129, SHA-256 85523c97cd39129b88710cec9d2435fbf5294820e4c019f640649a2ad98809e1. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_59.hex_24.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a18710cd5ae6b2207318
import Definitions.hex_8e.hex_8a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_cb28b2638df2307d205d
import Definitions.hex_58.hex_cc.Def_D1Bound5_Prove2MeTransfer_cachedSlice_fa0925f816e7a22fc2bc
import Definitions.hex_5d.hex_ed.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3e7f89002099c9540035
import Definitions.hex_74.hex_45.Def_D1Bound5_Prove2MeTransfer_cachedSlice_01454d0edd5897d93d4d
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared23
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a18710cd5ae6b2207318 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_cb28b2638df2307d205d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_fa0925f816e7a22fc2bc (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3e7f89002099c9540035 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_01454d0edd5897d93d4d))))

end D1Bound5.PairLightPrepared23
end


