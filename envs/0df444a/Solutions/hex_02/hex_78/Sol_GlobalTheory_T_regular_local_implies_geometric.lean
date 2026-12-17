-- Prove2me | solution 1 for GlobalTheory.T.regular_local_implies_geometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:21:06.841006+00:00
-- url     : https://prove2.me/submissions/42896e63-b3f9-4d85-a4ec-32551c6a28f0

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalImpliesGeometric
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_c9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalImpliesGeometricStatement
import Theorems.hex_cf.hex_fd.Thm_GlobalTheory_DetHT_geoSt_of_regLocSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DetHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : RegLocSt → GeoSt := by
  first | exact @GlobalTheory.DetHT.geoSt_of_regLocSt | exact GlobalTheory.DetHT.geoSt_of_regLocSt | (intros; apply GlobalTheory.DetHT.geoSt_of_regLocSt <;> assumption)
end _root_.GlobalTheory.T
