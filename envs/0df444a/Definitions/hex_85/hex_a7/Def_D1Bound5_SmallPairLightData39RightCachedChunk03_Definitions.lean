-- Prove2me | Definitions.hex_85.hex_a7.Def_D1Bound5_SmallPairLightData39RightCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData39RightCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-23T23:25:41.045032+00:00
-- url     : https://prove2.me/theorems/85a7cfcf-2cf7-43e6-b9bd-dbe5ba819262
-- title:
--   Small Pair Light Data39Right Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared39.rightCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData39RightCachedChunk03.lean, lines 8-124, SHA-256 73d3e612a50095ae5c4f09211898f4a5750ddfcdbc7680ec1496a161d82405c7. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_e5.hex_20.Def_D1Bound5_Prove2MeTransfer_cachedSlice_413513239a631559f6a8
import Definitions.hex_c4.hex_56.Def_D1Bound5_Prove2MeTransfer_cachedSlice_1e69fac100af5482479f
import Definitions.hex_e5.hex_8f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ede65cbbac32cca1ac7d
import Definitions.hex_59.hex_0d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6009207a23d540b54954
import Definitions.hex_69.hex_fc.Def_D1Bound5_Prove2MeTransfer_cachedSlice_40a12b6e5bd9f92c2ed2
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared39
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_413513239a631559f6a8 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_1e69fac100af5482479f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ede65cbbac32cca1ac7d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6009207a23d540b54954 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_40a12b6e5bd9f92c2ed2))))

end D1Bound5.PairLightPrepared39
end


