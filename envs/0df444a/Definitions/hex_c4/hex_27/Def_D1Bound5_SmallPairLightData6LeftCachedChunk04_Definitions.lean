-- Prove2me | Definitions.hex_c4.hex_27.Def_D1Bound5_SmallPairLightData6LeftCachedChunk04_Definitions
-- name    : D1Bound5_SmallPairLightData6LeftCachedChunk04_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:11:44.578489+00:00
-- url     : https://prove2.me/theorems/c4273040-671b-4546-ae5d-249ae955e47c
-- title:
--   Small Pair Light Data6Left Cached Chunk04
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared6.leftCachedChunk04`.
-- source:
--   D1Bound5/SmallPairLightData6LeftCachedChunk04.lean, lines 8-109, SHA-256 d9308bdbdc460ce006762e75eb4c381dab75e1355a8894a7c352546abc002f52. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_f8.hex_7f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_648854bf906116463dd4
import Definitions.hex_47.hex_c5.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ae17b88d8871341d4b22
import Definitions.hex_9b.hex_2a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_871089c97babed76c03a
import Definitions.hex_27.hex_91.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e648a018fc282f187e12
import Definitions.hex_59.hex_7d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_72460c0cad1efa080abb
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def leftCachedChunk04 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_648854bf906116463dd4 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ae17b88d8871341d4b22 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_871089c97babed76c03a (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e648a018fc282f187e12 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_72460c0cad1efa080abb))))

end D1Bound5.PairLightPrepared6
end


