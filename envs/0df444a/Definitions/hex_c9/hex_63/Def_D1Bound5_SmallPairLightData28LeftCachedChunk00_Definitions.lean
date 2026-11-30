-- Prove2me | Definitions.hex_c9.hex_63.Def_D1Bound5_SmallPairLightData28LeftCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData28LeftCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:15:22.449134+00:00
-- url     : https://prove2.me/theorems/c963f573-95f5-417b-a952-ed2e5dcf8f9e
-- title:
--   Small Pair Light Data28Left Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared28.leftCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData28LeftCachedChunk00.lean, lines 7-129, SHA-256 623d0e2cf3debec05b63cde04f9c278cd5de6de4fb6c70e9e1757ad29b62a986. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_3f.hex_5c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f2d65d6ddcd7c95f568f
import Definitions.hex_f3.hex_d4.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7127d33e2d0bfd184fcb
import Definitions.hex_fb.hex_e2.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3ff7953b51f2ebfb0c73
import Definitions.hex_ff.hex_2e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d8ac3860b97566c6454c
import Definitions.hex_77.hex_a4.Def_D1Bound5_Prove2MeTransfer_cachedSlice_bcb7fd06f04b67d3252f
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f2d65d6ddcd7c95f568f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7127d33e2d0bfd184fcb (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3ff7953b51f2ebfb0c73 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d8ac3860b97566c6454c _root_.D1Bound5.Prove2MeTransfer.cachedSlice_bcb7fd06f04b67d3252f))))

end D1Bound5.PairLightPrepared28
end


