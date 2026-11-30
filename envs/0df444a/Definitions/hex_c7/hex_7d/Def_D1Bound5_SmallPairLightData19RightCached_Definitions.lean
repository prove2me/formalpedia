-- Prove2me | Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
-- name    : D1Bound5_SmallPairLightData19RightCached_Definitions
-- status  : Definition
-- author  : @tp
-- created : 2026-10-24T01:41:11.643008+00:00
-- url     : https://prove2.me/theorems/c77dddb7-d955-402b-9d9b-d46de4b7cfa2
-- title:
--   Small Pair Light Data19Right Cached
-- statement:
--   Cached exact coordinate data used by the selected-floor tests on the finite small-pair vertex lists. The named objects in this bundle include `PairLightPrepared19.rightCached`.
-- source:
--   D1Bound5/SmallPairLightData19RightCached.lean, lines 8-455, SHA-256 93a39c05c9137d84562ea2f7ec5428f2f4c1771248025ece5e808770aa01a52f. Project: https://github.com/tomislav-math/d1-bound5-lean

import Definitions.hex_0e.hex_59.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6883880822cbc5d4022e
import Definitions.hex_f4.hex_e0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_31392fdae439086cb919
import Definitions.hex_55.hex_5e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_409dd8d33d653fcf2924
import Definitions.hex_85.hex_6b.Def_D1Bound5_Prove2MeTransfer_cachedSlice_2b364651b23757275394
import Definitions.hex_b6.hex_cf.Def_D1Bound5_Prove2MeTransfer_cachedSlice_a9927a2d4f83bcb0f808
import Definitions.hex_55.hex_ef.Def_D1Bound5_Prove2MeTransfer_cachedSlice_725df892d562f6692a28
import Definitions.hex_e3.hex_ef.Def_D1Bound5_Prove2MeTransfer_cachedSlice_db17a7456a08d1bf7af4
import Definitions.hex_10.hex_d9.Def_D1Bound5_Prove2MeTransfer_cachedSlice_92de6e269b10333a0841
import Definitions.hex_b7.hex_1e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_104e1dc7c29b41eae1d8
import Definitions.hex_9a.hex_de.Def_D1Bound5_Prove2MeTransfer_cachedSlice_d522e8c5ea6cbfbd0edb
import Definitions.hex_91.hex_d0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7118653832f1a9e312e3
import Definitions.hex_16.hex_3d.Def_D1Bound5_Prove2MeTransfer_cachedSlice_acbc6bca72f93d9481b4
import Definitions.hex_9f.hex_58.Def_D1Bound5_Prove2MeTransfer_cachedSlice_ead732450a54362789ae
import Definitions.hex_a6.hex_b0.Def_D1Bound5_Prove2MeTransfer_cachedSlice_4af2edb26b8f701339be
import Definitions.hex_96.hex_ee.Def_D1Bound5_Prove2MeTransfer_cachedSlice_7414cc5bfb7967470e27
import Definitions.hex_9c.hex_c3.Def_D1Bound5_Prove2MeTransfer_cachedSlice_3c0594a099bee889778a
import Definitions.hex_e3.hex_0e.Def_D1Bound5_Prove2MeTransfer_cachedSlice_df25ae5f22e66b98efff
import Definitions.hex_5f.hex_73.Def_D1Bound5_Prove2MeTransfer_cachedSlice_6b1465ae90a5c655d38b
import Definitions.hex_1a.hex_da.Def_D1Bound5_Prove2MeTransfer_cachedSlice_b16c3f40cb8541fd2a38
import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions

section
namespace D1Bound5.PairLightPrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option compiler.extract_closed false

def rightCached : List PairLightCachedVertex := (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6883880822cbc5d4022e (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_31392fdae439086cb919 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_409dd8d33d653fcf2924 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_2b364651b23757275394 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_a9927a2d4f83bcb0f808 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_725df892d562f6692a28 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_db17a7456a08d1bf7af4 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_92de6e269b10333a0841 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_104e1dc7c29b41eae1d8 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_d522e8c5ea6cbfbd0edb (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7118653832f1a9e312e3 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_acbc6bca72f93d9481b4 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_ead732450a54362789ae (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_4af2edb26b8f701339be (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_7414cc5bfb7967470e27 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_3c0594a099bee889778a (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_df25ae5f22e66b98efff (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.cachedSlice_6b1465ae90a5c655d38b _root_.D1Bound5.Prove2MeTransfer.cachedSlice_b16c3f40cb8541fd2a38))))))))))))))))))

end D1Bound5.PairLightPrepared19
end


