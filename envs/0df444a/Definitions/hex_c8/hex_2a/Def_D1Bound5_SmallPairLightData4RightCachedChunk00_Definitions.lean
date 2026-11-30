-- Prove2me | Definitions.hex_c8.hex_2a.Def_D1Bound5_SmallPairLightData4RightCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData4RightCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:30:57.694583+00:00
-- url     : https://prove2.me/theorems/c82a69e4-f8b7-4e32-b7cf-d561f0fea439
-- title:
--   Small Pair Light Data4Right Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared4.rightCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData4RightCachedChunk00.lean, lines 9-110, SHA-256 8c0ed5f012100254c4a69e71fe38e67340aceeadaa71a6a4021a3531b47270b9. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_09.hex_44.Def_D1Bound5_Prove2MeTransfer_cachedSlice_5a1dc92ca617f59cf03f
import Definitions.hex_60.hex_40.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b6813b16a3316153ba9d
import Definitions.hex_d9.hex_71.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ec999ee205c88d67664f
import Definitions.hex_1c.hex_5f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_72a4b7d81ded78e5f03a
import Definitions.hex_a7.hex_c3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_62c558902a5e0cd79e65
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


noncomputable def rightCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_5a1dc92ca617f59cf03f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b6813b16a3316153ba9d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ec999ee205c88d67664f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_72a4b7d81ded78e5f03a _root_.D1Bound5.Prove2MeTransfer.cachedSlice_62c558902a5e0cd79e65))))

end D1Bound5.PairLightPrepared4
end


