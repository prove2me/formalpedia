-- Prove2me | Definitions.hex_3d.hex_01.Def_D1Bound5_SmallPairLightData36RightCachedChunk00_Definitions
-- name    : D1Bound5_SmallPairLightData36RightCachedChunk00_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:38:12.43646+00:00
-- url     : https://prove2.me/theorems/3d01f5ef-b190-4a74-ac79-9e332b6caf24
-- title:
--   Small Pair Light Data36Right Cached Chunk00
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared36.rightCachedChunk00`.
-- source:
--   D1Bound5/SmallPairLightData36RightCachedChunk00.lean, lines 7-129, SHA-256 003ad3787e46b2d030472c6630cedf19e451b46ea44f32219788c000cbd0c9e4. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_ed.hex_18.Def_D1Bound5_Prove2MeTransfer_cachedSlice_be4f1b8c6f700d3ca7e6
import Definitions.hex_de.hex_7c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_267db125f5b7122c9e16
import Definitions.hex_aa.hex_70.Def_D1Bound5_Prove2MeTransfer_cachedSlice_dc480a80017233a7cd9d
import Definitions.hex_bf.hex_44.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8676472e9338783cfa03
import Definitions.hex_dd.hex_c9.Def_D1Bound5_Prove2MeTransfer_cachedSlice_df6ae94591f628ef5d33
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk00 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_be4f1b8c6f700d3ca7e6 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_267db125f5b7122c9e16 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_dc480a80017233a7cd9d (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8676472e9338783cfa03 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_df6ae94591f628ef5d33))))

end D1Bound5.PairLightPrepared36
end


