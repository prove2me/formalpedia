-- Prove2me | Definitions.hex_9c.hex_5c.Def_D1Bound5_SmallPairLightData21RightCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData21RightCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:44:57.676583+00:00
-- url     : https://prove2.me/theorems/9c5c8d39-4cad-462e-a0eb-d17c5d05958f
-- title:
--   Small Pair Light Data21Right Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared21.rightCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData21RightCachedChunk00.lean, lines 7-129, SHA-256 005ce98977499d50059faf2697afda48e9d959a3535c8ba41dd0ec3ce2d7b1c7. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_95.hex_0c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_78af10b8d2857240eb0e
import Definitions.hex_f9.hex_cb.Def_D1Bound5_Prove2MeTransfer_cachedSlice_373c01b16a1659817563
import Definitions.hex_ec.hex_ed.Def_D1Bound5_Prove2MeTransfer_cachedSlice_13bd7e2d972a11f6a2cd
import Definitions.hex_8f.hex_27.Def_D1Bound5_Prove2MeTransfer_cachedSlice_92b8bc4893d4611321ff
import Definitions.hex_16.hex_1f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ae396fefb4357c21a2ac
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_78af10b8d2857240eb0e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_373c01b16a1659817563 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_13bd7e2d972a11f6a2cd (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_92b8bc4893d4611321ff _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ae396fefb4357c21a2ac))))

end D1Bound5.PairLightPrepared21
end


