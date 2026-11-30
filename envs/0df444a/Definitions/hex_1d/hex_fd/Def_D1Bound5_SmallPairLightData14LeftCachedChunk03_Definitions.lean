-- Prove2me | Definitions.hex_1d.hex_fd.Def_D1Bound5_SmallPairLightData14LeftCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData14LeftCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:39:14.367963+00:00
-- url     : https://prove2.me/theorems/1dfdfb36-105d-4df2-94fc-1c8731c3978f
-- title:
--   Small Pair Light Data14Left Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared14.leftCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData14LeftCachedChunk03.lean, lines 7-129, SHA-256 73941d4321cc71b13bfa0704a5536d1c62a06b66a44f6ca176f3aee14b8f416c. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_4f.hex_79.Def_D1Bound5_Prove2MeTransfer_cachedSlice_e4d75255586c8282c8e7
import Definitions.hex_00.hex_5f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_1065eb4e4415a147110a
import Definitions.hex_5f.hex_67.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ff790699107520b60ccb
import Definitions.hex_a3.hex_da.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6d78174fbabcbe4ef580
import Definitions.hex_e7.hex_8a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4aca4c799ed7e7876c0d
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_e4d75255586c8282c8e7 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_1065eb4e4415a147110a (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ff790699107520b60ccb (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6d78174fbabcbe4ef580 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4aca4c799ed7e7876c0d))))

end D1Bound5.PairLightPrepared14
end


