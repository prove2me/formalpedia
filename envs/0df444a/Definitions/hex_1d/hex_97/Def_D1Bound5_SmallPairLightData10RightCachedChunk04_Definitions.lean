-- Prove2me | Definitions.hex_1d.hex_97.Def_D1Bound5_SmallPairLightData10RightCachedChunk04_Definitions
-- name    : D1Bound5_SmallPairLightData10RightCachedChunk04_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:49:18.824977+00:00
-- url     : https://prove2.me/theorems/1d97cab1-8f1c-4ab5-9221-f08abaff60a1
-- title:
--   Small Pair Light Data10Right Cached Chunk04
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared10.rightCachedChunk04`.
-- source:
--   D1Bound5/SmallPairLightData10RightCachedChunk04.lean, lines 8-109, SHA-256 80832ab6d3d134d38ad68c9194b55a915f26d4c4a1470b4637dd3bd5a9e667e6. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_e1.hex_84.Def_D1Bound5_Prove2MeTransfer_cachedSlice_213cd21f6690b2545bcf
import Definitions.hex_d6.hex_1d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8f155e7657f447685dda
import Definitions.hex_4b.hex_3f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0fcec737769f3454b8eb
import Definitions.hex_b1.hex_ae.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0dbd65677d5f20d1dce6
import Definitions.hex_9c.hex_42.Def_D1Bound5_Prove2MeTransfer_cachedSlice_195ef91d782e8cc92c7f
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared10
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def rightCachedChunk04 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_213cd21f6690b2545bcf (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8f155e7657f447685dda (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0fcec737769f3454b8eb (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0dbd65677d5f20d1dce6 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_195ef91d782e8cc92c7f))))

end D1Bound5.PairLightPrepared10
end


