-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge.expGaugeOf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:58.730765+00:00
-- url     : https://prove2.me/submissions/ab2e4515-8b26-4513-8741-f1a96a873479

import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_77.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CocChart
import Definitions.hex_7f.hex_bd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SubstCoeRename
import Definitions.hex_9d.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhTwoValHolds
import Definitions.hex_3f.hex_e0.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGJAd
import Definitions.hex_6b.hex_13.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGUPf
import Definitions.hex_f6.hex_31.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGOPf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Definitions.hex_98.hex_ed.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGauge
import Theorems.hex_3c.hex_5a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGauge_expGaugeOf_of
import Theorems.hex_8f.hex_56.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_expActOf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge
theorem _root_.solution (hE : LinEigSt) : ExpGaugeOfSt := expGaugeOf_of (expActOf_of hE)
end Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGauge
