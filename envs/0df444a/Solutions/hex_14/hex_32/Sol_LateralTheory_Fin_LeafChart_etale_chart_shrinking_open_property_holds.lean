-- Prove2me | solution 1 for LateralTheory.Fin.LeafChart.etale_chart_shrinking_open_property_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:47:57.46397+00:00
-- url     : https://prove2.me/submissions/f42521da-8988-4249-bde2-0a1b08db94dd

import Definitions.hex_30.hex_ae.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocPf
import Definitions.hex_fe.hex_3b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafShrinkPf
import Definitions.hex_77.hex_91.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRankPf
import Definitions.hex_14.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPickPf
import Definitions.hex_c7.hex_81.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSpanPf
import Definitions.hex_62.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEtPf
import Definitions.hex_ca.hex_4d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCoordPf
import Definitions.hex_f9.hex_77.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSecPf
import Definitions.hex_f1.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPolyPf
import Definitions.hex_6e.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbhdPf
import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_af.hex_03.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafChart
import Theorems.hex_9b.hex_8f.Thm_LateralTheory_CohomologicalPurity_ChartCut_LeafShrink_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafChart
namespace LateralTheory.Fin.LeafChart
theorem _root_.solution : LateralTheory.CohomologicalPurity.ChartCut.LeafShrink := by
  apply LateralTheory.CohomologicalPurity.ChartCut.LeafShrink_of
end LateralTheory.Fin.LeafChart
