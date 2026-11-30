-- Prove2me | Definitions.hex_fa.hex_2e.Def_D1Bound5_SmallPairLightData8RightCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData8RightCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:57:12.023311+00:00
-- url     : https://prove2.me/theorems/fa2e147a-cbd7-49fb-b310-cbd48d9d63e8
-- title:
--   Small Pair Light Data8Right Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared8.rightCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData8RightCachedChunk03.lean, lines 8-109, SHA-256 6fae6fd3dde9bc235a41b90905107d1457434e892e27e83533e21e2cf53fee67. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_ce.hex_7a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_922f8d557b6dd45bb08d
import Definitions.hex_ef.hex_5c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_20a54a6468f5441a7df6
import Definitions.hex_62.hex_19.Def_D1Bound5_Prove2MeTransfer_cachedSlice_9b42b175d7b75ed4350d
import Definitions.hex_24.hex_46.Def_D1Bound5_Prove2MeTransfer_cachedSlice_dea4d7d2dee52c602744
import Definitions.hex_84.hex_21.Def_D1Bound5_Prove2MeTransfer_cachedSlice_826023c6a46ca91352c9
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def rightCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_922f8d557b6dd45bb08d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_20a54a6468f5441a7df6 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_9b42b175d7b75ed4350d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_dea4d7d2dee52c602744 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_826023c6a46ca91352c9))))

end D1Bound5.PairLightPrepared8
end


