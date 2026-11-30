-- Prove2me | Definitions.hex_ae.hex_9f.Def_D1Bound5_SmallPairLightData6RightCachedChunk03_Definitions
-- name    : D1Bound5_SmallPairLightData6RightCachedChunk03_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:44:48.869591+00:00
-- url     : https://prove2.me/theorems/ae9f786d-ba72-44ff-aa47-bd9dcf8bdd3e
-- title:
--   Small Pair Light Data6Right Cached Chunk03
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared6.rightCachedChunk03`.
-- source:
--   D1Bound5/SmallPairLightData6RightCachedChunk03.lean, lines 8-109, SHA-256 5b67418fcbfc505be719cdfc0b0fcd861f0a94b6a708dadde796d9d1858bca07. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_bf.hex_c4.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b65c09106fb9fa82ea39
import Definitions.hex_94.hex_1c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4cae5eee311be82c423e
import Definitions.hex_db.hex_ef.Def_D1Bound5_Prove2MeTransfer_cachedSlice_73352e3666bac200441f
import Definitions.hex_b4.hex_31.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3cfe7b530e0ffa53665f
import Definitions.hex_d5.hex_df.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d1168d1fb5334596b894
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def rightCachedChunk03 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b65c09106fb9fa82ea39 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4cae5eee311be82c423e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_73352e3666bac200441f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3cfe7b530e0ffa53665f _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d1168d1fb5334596b894))))

end D1Bound5.PairLightPrepared6
end


