-- Prove2me | Definitions.hex_ef.hex_95.Def_D1Bound5_SmallPairLightData6RightCachedChunk04_Definitions
-- name    : D1Bound5_SmallPairLightData6RightCachedChunk04_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:02:37.216201+00:00
-- url     : https://prove2.me/theorems/ef955d25-4cb1-491d-90fe-fce2ae29fb65
-- title:
--   Small Pair Light Data6Right Cached Chunk04
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared6.rightCachedChunk04`.
-- source:
--   D1Bound5/SmallPairLightData6RightCachedChunk04.lean, lines 8-109, SHA-256 5358907ac5653df93a53b955f18dc705289e333ff8232026476c04598dab1a59. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_27.hex_0e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8839d0542404c5e86024
import Definitions.hex_d9.hex_75.Def_D1Bound5_Prove2MeTransfer_cachedSlice_fd5482beb12c82e04b9d
import Definitions.hex_d1.hex_ad.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c8e9d358ef3d3075038e
import Definitions.hex_6d.hex_14.Def_D1Bound5_Prove2MeTransfer_cachedSlice_5bfcf1853b1854f0f04d
import Definitions.hex_0a.hex_a4.Def_D1Bound5_Prove2MeTransfer_cachedSlice_62c97f564f1806bcd4c7
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def rightCachedChunk04 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8839d0542404c5e86024 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_fd5482beb12c82e04b9d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c8e9d358ef3d3075038e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_5bfcf1853b1854f0f04d _root_.D1Bound5.Prove2MeTransfer.cachedSlice_62c97f564f1806bcd4c7))))

end D1Bound5.PairLightPrepared6
end


