-- Prove2me | Definitions.hex_15.hex_39.Def_D1Bound5_SmallPairLightData14LeftCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData14LeftCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:53:10.970146+00:00
-- url     : https://prove2.me/theorems/1539fc33-88cb-44ac-9bfe-673f2826b3a9
-- title:
--   Small Pair Light Data14Left Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared14.leftCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData14LeftCachedChunk00.lean, lines 7-129, SHA-256 fe7273a45e22165cfaf75612385c23552e4827791e4e2b19b953002ec3701a59. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_42.hex_1a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f34028af7fffe055c77a
import Definitions.hex_fb.hex_8c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e2d4b93f9c8eb0dee04f
import Definitions.hex_2d.hex_02.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ca32649e1df801d1b0fd
import Definitions.hex_8a.hex_f0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6435913e93811f241ce8
import Definitions.hex_36.hex_3b.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c607bb3d1ba118bf9eec
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f34028af7fffe055c77a (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e2d4b93f9c8eb0dee04f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ca32649e1df801d1b0fd (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6435913e93811f241ce8 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c607bb3d1ba118bf9eec))))

end D1Bound5.PairLightPrepared14
end


