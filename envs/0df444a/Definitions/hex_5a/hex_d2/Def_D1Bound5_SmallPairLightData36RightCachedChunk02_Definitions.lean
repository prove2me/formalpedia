-- Prove2me | Definitions.hex_5a.hex_d2.Def_D1Bound5_SmallPairLightData36RightCachedChunk02_Definitions
-- name    : D1Bound5_SmallPairLightData36RightCachedChunk02_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:10:43.75223+00:00
-- url     : https://prove2.me/theorems/5ad27eee-e628-4b61-83ea-7307b21699a8
-- title:
--   Small Pair Light Data36Right Cached Chunk02
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared36.rightCachedChunk02`.
-- source:
--   D1Bound5/SmallPairLightData36RightCachedChunk02.lean, lines 7-129, SHA-256 588a23a3a674d3941806deb9f1bd08f0c9bd01d98cb790ff31a6c45c7c743f84. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_97.hex_06.Def_D1Bound5_Prove2MeTransfer_cachedSlice_fc2fa8f2f55ccd2fe206
import Definitions.hex_39.hex_be.Def_D1Bound5_Prove2MeTransfer_cachedSlice_368ebaea50011ba16e4b
import Definitions.hex_35.hex_7c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b711161e64c845276b60
import Definitions.hex_cf.hex_a9.Def_D1Bound5_Prove2MeTransfer_cachedSlice_16ca17c011d353369cb0
import Definitions.hex_ea.hex_8d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c7ddab1f3b8fecab8eb5
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk02 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_fc2fa8f2f55ccd2fe206 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_368ebaea50011ba16e4b (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b711161e64c845276b60 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_16ca17c011d353369cb0 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c7ddab1f3b8fecab8eb5))))

end D1Bound5.PairLightPrepared36
end


