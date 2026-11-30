-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_gauge_glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:50:40.474127+00:00
-- url     : https://prove2.me/submissions/2c1a8786-4586-4a47-a440-67e80d028749

import Definitions.hex_ed.hex_7c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndAll
import Definitions.hex_8a.hex_1e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFixAsm
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_98.hex_ed.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGauge
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
import Theorems.hex_85.hex_05.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_gauge
import Theorems.hex_a7.hex_4a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_frTruncFix_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hGauge : ExpGaugeOfSt) (hGlob : ReciprocityTheory.ChartRestriction.G.Out.GlobalFnsSt) : ChartIndepSt2 :=
  chartIndep2_of_gauge hGauge hGlob frTruncFix_holds
end Formalism.MainNotions.ModuliIntegralCharts.H1
