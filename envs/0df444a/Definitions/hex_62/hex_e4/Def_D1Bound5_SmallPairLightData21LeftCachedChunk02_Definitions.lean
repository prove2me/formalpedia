-- Prove2me | Definitions.hex_62.hex_e4.Def_D1Bound5_SmallPairLightData21LeftCachedChunk02_Definitions
-- name    : D1Bound5_SmallPairLightData21LeftCachedChunk02_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:49:17.61837+00:00
-- url     : https://prove2.me/theorems/62e462aa-5f07-41f8-a02f-b0f2a083a4ef
-- title:
--   Small Pair Light Data21Left Cached Chunk02
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared21.leftCachedChunk02`.
-- source:
--   D1Bound5/SmallPairLightData21LeftCachedChunk02.lean, lines 7-129, SHA-256 7010dd7131039c20a3f6c6f6b07568c496690a5c7112ca7d9c30f30d3731fcec. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_11.hex_65.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f689158224dd60b3e106
import Definitions.hex_75.hex_02.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6351cb35f30aa77232f8
import Definitions.hex_b7.hex_4d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6785fdac70b5ce649415
import Definitions.hex_dc.hex_85.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b9282a3c9ceab51ecb31
import Definitions.hex_39.hex_4b.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ed18860b38bef2ec24c5
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk02 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f689158224dd60b3e106 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6351cb35f30aa77232f8 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6785fdac70b5ce649415 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b9282a3c9ceab51ecb31 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ed18860b38bef2ec24c5))))

end D1Bound5.PairLightPrepared21
end


