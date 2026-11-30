-- Prove2me | Definitions.hex_80.hex_d8.Def_D1Bound5_SmallPairLightData36LeftCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData36LeftCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:06:40.994984+00:00
-- url     : https://prove2.me/theorems/80d85678-f106-4ca8-912d-dbda8b6fd6ab
-- title:
--   Small Pair Light Data36Left Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared36.leftCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData36LeftCachedChunk03.lean, lines 7-129, SHA-256 25731f98e2b817927edda4022fdbd50e555f3885ce01334ff616fb0210579ba3. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_f1.hex_34.Def_D1Bound5_Prove2MeTransfer_cachedSlice_60d5d82674279808c23e
import Definitions.hex_b1.hex_30.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b975c1b4207ad30a1224
import Definitions.hex_1b.hex_ac.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ab8eed440cdc1b6f6146
import Definitions.hex_34.hex_1f.Def_D1Bound5_Prove2MeTransfer_cachedSlice_dfad20faab4a159390eb
import Definitions.hex_0c.hex_17.Def_D1Bound5_Prove2MeTransfer_cachedSlice_9e18efcfdf944a9de049
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def leftCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_60d5d82674279808c23e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b975c1b4207ad30a1224 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ab8eed440cdc1b6f6146 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_dfad20faab4a159390eb _root_.D1Bound5.Prove2MeTransfer.cachedSlice_9e18efcfdf944a9de049))))

end D1Bound5.PairLightPrepared36
end


