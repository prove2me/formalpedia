-- Prove2me | Definitions.hex_40.hex_e8.Def_D1Bound5_SmallPairLightData39RightCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData39RightCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:32:11.30823+00:00
-- url     : https://prove2.me/theorems/40e81a77-c917-451b-aadb-4e5ea5404984
-- title:
--   Small Pair Light Data39Right Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared39.rightCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData39RightCachedChunk00.lean, lines 8-124, SHA-256 15c96ba3f349fc11c5148f4dd3f423bc938b185317e4904371d0a72c706154c4. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_5e.hex_15.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6d5a3bbe6e03dbea2bb9
import Definitions.hex_51.hex_b3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7397990f22a2d3da12cd
import Definitions.hex_d2.hex_01.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d5d10b983d22d3cbae1d
import Definitions.hex_7f.hex_34.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e64f3f14b3fe586f9ae6
import Definitions.hex_b2.hex_1c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_84d2e605503323a16b18
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared39
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6d5a3bbe6e03dbea2bb9 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7397990f22a2d3da12cd (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d5d10b983d22d3cbae1d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e64f3f14b3fe586f9ae6 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_84d2e605503323a16b18))))

end D1Bound5.PairLightPrepared39
end


