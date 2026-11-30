-- Prove2me | Definitions.hex_bc.hex_ec.Def_D1Bound5_SmallPairLightData15RightCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData15RightCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-23T23:27:06.471759+00:00
-- url     : https://prove2.me/theorems/bceca85b-944c-47ef-8a41-6c2b3827bae6
-- title:
--   Small Pair Light Data15Right Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared15.rightCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData15RightCachedChunk03.lean, lines 7-129, SHA-256 4ccf066d34fcd1f708106bd3c889304f6bf43a0e545e1e5611cf2685b34e01d1. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_b8.hex_9f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0c2fb4ff44eefc5f5989
import Definitions.hex_5f.hex_ae.Def_D1Bound5_Prove2MeTransfer_cachedSlice_fd8d1f186148a1239b80
import Definitions.hex_6e.hex_45.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ca70b203faef4ad4cb4d
import Definitions.hex_1e.hex_e3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_2050060b7c1eab414b5c
import Definitions.hex_53.hex_43.Def_D1Bound5_Prove2MeTransfer_cachedSlice_41a10414eb6854b283fb
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0c2fb4ff44eefc5f5989 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_fd8d1f186148a1239b80 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ca70b203faef4ad4cb4d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_2050060b7c1eab414b5c _root_.D1Bound5.Prove2MeTransfer.cachedSlice_41a10414eb6854b283fb))))

end D1Bound5.PairLightPrepared15
end


