-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.nabUniq_of_glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:40:20.574824+00:00
-- url     : https://prove2.me/submissions/6e5dc627-d079-4c21-bb6f-a030adbfd1cf

import Definitions.hex_ed.hex_7c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndAll
import Definitions.hex_8a.hex_1e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFixAsm
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_98.hex_ed.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGauge
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
import Theorems.hex_78.hex_c4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_glob
import Theorems.hex_1a.hex_88.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_nabUniq_of_chartIndep2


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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hGlob : ReciprocityTheory.ChartRestriction.G.Out.GlobalFnsSt) {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Host E} {Dw : Datum H} {l : Level H} (Xo : Moduli Dw l) (c : Coeff l) : NabUniq Xo c :=
  nabUniq_of_chartIndep2 (chartIndep2_of_glob hGlob) Xo c
end Formalism.MainNotions.ModuliIntegralCharts.H1
