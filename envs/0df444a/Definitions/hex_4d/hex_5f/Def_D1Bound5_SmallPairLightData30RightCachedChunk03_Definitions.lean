-- Prove2me | Definitions.hex_4d.hex_5f.Def_D1Bound5_SmallPairLightData30RightCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData30RightCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:44:46.293988+00:00
-- url     : https://prove2.me/theorems/4d5fd29a-86f7-4454-8b6d-54caa8a74a1c
-- title:
--   Small Pair Light Data30Right Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared30.rightCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData30RightCachedChunk03.lean, lines 7-129, SHA-256 62c77fe2ddd9d00d999160b76fcdcaa84ee9859c00adfa908f7f3f7dd8384744. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_1c.hex_bb.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8ff5abfb80be170bf39a
import Definitions.hex_6c.hex_3e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7fda1b3c1ed20fd2cf94
import Definitions.hex_0b.hex_dc.Def_D1Bound5_Prove2MeTransfer_cachedSlice_60f2e21f6eec69b62a30
import Definitions.hex_0a.hex_ea.Def_D1Bound5_Prove2MeTransfer_cachedSlice_5b85d13af407f15b9851
import Definitions.hex_ca.hex_35.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a7ff524d78ac16f9b4bf
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8ff5abfb80be170bf39a (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7fda1b3c1ed20fd2cf94 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_60f2e21f6eec69b62a30 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_5b85d13af407f15b9851 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a7ff524d78ac16f9b4bf))))

end D1Bound5.PairLightPrepared30
end


