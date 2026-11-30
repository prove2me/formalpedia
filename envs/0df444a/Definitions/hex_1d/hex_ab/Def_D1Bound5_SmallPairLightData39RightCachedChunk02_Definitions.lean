-- Prove2me | Definitions.hex_1d.hex_ab.Def_D1Bound5_SmallPairLightData39RightCachedChunk02_Definitions
-- name    : D1Bound5_SmallPairLightData39RightCachedChunk02_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:54:11.603696+00:00
-- url     : https://prove2.me/theorems/1dabce32-4c82-43bf-b319-615c3e80fb33
-- title:
--   Small Pair Light Data39Right Cached Chunk02
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared39.rightCachedChunk02`.
-- source:
--   D1Bound5/SmallPairLightData39RightCachedChunk02.lean, lines 8-124, SHA-256 b2019cf83de0f64a4cf2773e5da3f61597c8ba50e31e2354a1ce364cd4c274bc. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_5c.hex_ef.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7e4a514a0955356765d8
import Definitions.hex_46.hex_df.Def_D1Bound5_Prove2MeTransfer_cachedSlice_f596eaca503b09407e13
import Definitions.hex_13.hex_67.Def_D1Bound5_Prove2MeTransfer_cachedSlice_92747ecf7cafc2ceb047
import Definitions.hex_ec.hex_83.Def_D1Bound5_Prove2MeTransfer_cachedSlice_12b6a9cf14b22ee43979
import Definitions.hex_4b.hex_85.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8f93e684ef8500ebcc2e
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared39
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable
def rightCachedChunk02 : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7e4a514a0955356765d8 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_f596eaca503b09407e13 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_92747ecf7cafc2ceb047 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_12b6a9cf14b22ee43979 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8f93e684ef8500ebcc2e))))

end D1Bound5.PairLightPrepared39
end


