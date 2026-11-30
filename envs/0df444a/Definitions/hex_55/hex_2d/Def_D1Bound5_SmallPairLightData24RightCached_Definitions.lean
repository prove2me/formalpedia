-- Prove2me | Definitions.hex_55.hex_2d.Def_D1Bound5_SmallPairLightData24RightCached_Definitions
-- name    : D1Bound5_SmallPairLightData24RightCached_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-23T23:21:47.723414+00:00
-- url     : https://prove2.me/theorems/552daf47-5b6d-4e80-b524-636c3993905b
-- title:
--   Small Pair Light Data24Right Cached
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared24.rightCached`.
-- source:
--   D1Bound5/SmallPairLightData24RightCached.lean, lines 8-455, SHA-256 30130ab86b138093e7a29ce3e1bfdd0a681aa2f3587c5a1dbafa7431325760d8. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_a7.hex_d0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_1e1f69f715199e2934cf
import Definitions.hex_86.hex_67.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b1d8368407c1724531e8
import Definitions.hex_7e.hex_6e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_719dd1e8bc80e56cae5c
import Definitions.hex_de.hex_a6.Def_D1Bound5_Prove2MeTransfer_cachedSlice_81637442c9609f86b3bf
import Definitions.hex_cc.hex_21.Def_D1Bound5_Prove2MeTransfer_cachedSlice_5951487597edd9c94661
import Definitions.hex_44.hex_77.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0578af8e12cfcc8c49ef
import Definitions.hex_43.hex_7c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_926b1a6e4647c4fc0c68
import Definitions.hex_20.hex_75.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3376b1e08d470fb8c0e0
import Definitions.hex_52.hex_db.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d0c00234b8723e187610
import Definitions.hex_22.hex_85.Def_D1Bound5_Prove2MeTransfer_cachedSlice_bfb3b83fe6c17e685b22
import Definitions.hex_ce.hex_0a.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4be802929b545c2726ca
import Definitions.hex_b9.hex_c2.Def_D1Bound5_Prove2MeTransfer_cachedSlice_0afee1e5809214dd7513
import Definitions.hex_3f.hex_2b.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c5b9199f0ec4e07c6909
import Definitions.hex_ef.hex_55.Def_D1Bound5_Prove2MeTransfer_cachedSlice_5750d9e925eb35fa3e1f
import Definitions.hex_90.hex_b5.Def_D1Bound5_Prove2MeTransfer_cachedSlice_c1a8bff11eabd4f90b45
import Definitions.hex_67.hex_1c.Def_D1Bound5_Prove2MeTransfer_cachedSlice_8115a2f72aa194107b41
import Definitions.hex_d0.hex_37.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3569ea7f9933d524fcc2
import Definitions.hex_e6.hex_08.Def_D1Bound5_Prove2MeTransfer_cachedSlice_065472359555da035343
import Definitions.hex_aa.hex_a3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4ae2c8a6526cfdced2ac
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared24
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option compiler.extract_closed false

def rightCached : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_1e1f69f715199e2934cf (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b1d8368407c1724531e8 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_719dd1e8bc80e56cae5c (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_81637442c9609f86b3bf (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_5951487597edd9c94661 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0578af8e12cfcc8c49ef (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_926b1a6e4647c4fc0c68 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3376b1e08d470fb8c0e0 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d0c00234b8723e187610 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_bfb3b83fe6c17e685b22 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4be802929b545c2726ca (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_0afee1e5809214dd7513 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c5b9199f0ec4e07c6909 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_5750d9e925eb35fa3e1f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_c1a8bff11eabd4f90b45 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_8115a2f72aa194107b41 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3569ea7f9933d524fcc2 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_065472359555da035343 _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4ae2c8a6526cfdced2ac))))))))))))))))))

end D1Bound5.PairLightPrepared24
end


