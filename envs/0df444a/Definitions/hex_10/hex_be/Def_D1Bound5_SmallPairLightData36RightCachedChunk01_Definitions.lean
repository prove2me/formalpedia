-- Prove2me | Definitions.hex_10.hex_be.Def_D1Bound5_SmallPairLightData36RightCachedChunk01_Definitions
-- name    : D1Bound5_SmallPairLightData36RightCachedChunk01_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:11:39.257157+00:00
-- url     : https://prove2.me/theorems/10be2430-140c-444a-8731-14ed68388b88
-- title:
--   Small Pair Light Data36Right Cached Chunk01
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared36.rightCachedChunk01`.
-- source:
--   D1Bound5/SmallPairLightData36RightCachedChunk01.lean, lines 7-129, SHA-256 e331231123a5f9a606eb9195978cca6326e660a2d667c14ec0f88d13bea7eb24. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_cd.hex_b6.Def_D1Bound5_Prove2MeTransfer_cachedSlice_bf4947453cacdd448c74
import Definitions.hex_73.hex_7b.Def_D1Bound5_Prove2MeTransfer_cachedSlice_cdc816dcfe72ba1bbb3b
import Definitions.hex_fe.hex_29.Def_D1Bound5_Prove2MeTransfer_cachedSlice_12411dd679622d81a819
import Definitions.hex_65.hex_bb.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ebd794bdebc232e8d43f
import Definitions.hex_11.hex_61.Def_D1Bound5_Prove2MeTransfer_cachedSlice_dc1e2cd61c6eae35e9e2
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk01 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_bf4947453cacdd448c74 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_cdc816dcfe72ba1bbb3b (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_12411dd679622d81a819 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ebd794bdebc232e8d43f _root_.D1Bound5.Prove2MeTransfer.cachedSlice_dc1e2cd61c6eae35e9e2))))

end D1Bound5.PairLightPrepared36
end


