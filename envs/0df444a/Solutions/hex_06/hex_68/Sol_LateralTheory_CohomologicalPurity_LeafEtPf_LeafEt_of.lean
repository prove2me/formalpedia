-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafEtPf.LeafEt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:39:52.757811+00:00
-- url     : https://prove2.me/submissions/2ba65dad-27ac-4165-a888-cc80523a8470

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_62.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEtPf
import Theorems.hex_93.hex_46.Thm_LateralTheory_CohomologicalPurity_LeafEtPf_etale_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct KaehlerDifferential
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafEtPf
namespace LateralTheory.CohomologicalPurity.LeafEtPf
theorem _root_.solution : ChartCut.LeafEt := by
  intro n R A ι _ _ _ _ z hn hA hspan
  exact etale_main n R A ι z hn hA hspan
end LateralTheory.CohomologicalPurity.LeafEtPf
