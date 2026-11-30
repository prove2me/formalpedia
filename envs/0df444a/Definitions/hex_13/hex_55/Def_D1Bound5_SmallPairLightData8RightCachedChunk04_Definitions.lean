-- Prove2me | Definitions.hex_13.hex_55.Def_D1Bound5_SmallPairLightData8RightCachedChunk04_Definitions
-- name    : D1Bound5_SmallPairLightData8RightCachedChunk04_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-23T23:25:11.993684+00:00
-- url     : https://prove2.me/theorems/1355efd2-7f0f-476f-9d17-c20c948c206d
-- title:
--   Small Pair Light Data8Right Cached Chunk04
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared8.rightCachedChunk04`.
-- source:
--   D1Bound5/SmallPairLightData8RightCachedChunk04.lean, lines 8-109, SHA-256 93063813c8d7d58e791ed5bda04e159634250e957a6405829750dc145f58dcf3. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_ca.hex_3d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_50fab1de0d4819a21efc
import Definitions.hex_9b.hex_5f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_9cd52f9f350fefc17006
import Definitions.hex_74.hex_de.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4069754d6f95b732d0fa
import Definitions.hex_06.hex_e8.Def_D1Bound5_Prove2MeTransfer_cachedSlice_128403cf1ae960cd1bcb
import Definitions.hex_7f.hex_ae.Def_D1Bound5_Prove2MeTransfer_cachedSlice_13de5fad20c1cce702e7
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def rightCachedChunk04 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_50fab1de0d4819a21efc (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_9cd52f9f350fefc17006 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4069754d6f95b732d0fa (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_128403cf1ae960cd1bcb _root_.D1Bound5.Prove2MeTransfer.cachedSlice_13de5fad20c1cce702e7))))

end D1Bound5.PairLightPrepared8
end


