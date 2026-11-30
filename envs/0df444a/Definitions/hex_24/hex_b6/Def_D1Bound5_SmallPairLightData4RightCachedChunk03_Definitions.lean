-- Prove2me | Definitions.hex_24.hex_b6.Def_D1Bound5_SmallPairLightData4RightCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData4RightCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T02:24:49.96698+00:00
-- url     : https://prove2.me/theorems/24b6efcb-39c4-488f-927c-eb2d9f3c19d3
-- title:
--   Small Pair Light Data4Right Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared4.rightCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData4RightCachedChunk03.lean, lines 9-110, SHA-256 0b0bb151f32643d439ad2ae8b014f200fe3cdf35fceede388b7fcae10afa4a16. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_77.hex_47.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b4296816830ac7271d42
import Definitions.hex_92.hex_e5.Def_D1Bound5_Prove2MeTransfer_cachedSlice_1b8e92505a5617535a3f
import Definitions.hex_33.hex_3b.Def_D1Bound5_Prove2MeTransfer_cachedSlice_89a01dbbb47ec6e262b7
import Definitions.hex_37.hex_85.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ec8e5d0f64626ae8abd1
import Definitions.hex_6d.hex_a9.Def_D1Bound5_Prove2MeTransfer_cachedSlice_05aa824e9ef5481196ea
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


noncomputable def rightCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b4296816830ac7271d42 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_1b8e92505a5617535a3f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_89a01dbbb47ec6e262b7 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ec8e5d0f64626ae8abd1 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_05aa824e9ef5481196ea))))

end D1Bound5.PairLightPrepared4
end


