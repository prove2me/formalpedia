-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafPolyPf.LeafPoly_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:06.677136+00:00
-- url     : https://prove2.me/submissions/d684aff0-919b-42de-8ee9-2f0041a804cf

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_f1.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPolyPf
import Theorems.hex_2e.hex_a7.Thm_LateralTheory_CohomologicalPurity_LeafPolyPf_leafPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafPolyPf
namespace LateralTheory.CohomologicalPurity.LeafPolyPf
theorem _root_.solution : LateralTheory.CohomologicalPurity.ChartCut.LeafPoly := leafPoly
end LateralTheory.CohomologicalPurity.LeafPolyPf
