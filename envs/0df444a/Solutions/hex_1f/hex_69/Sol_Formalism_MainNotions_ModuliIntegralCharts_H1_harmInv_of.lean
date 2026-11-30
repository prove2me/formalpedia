-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.harmInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:50:41.318857+00:00
-- url     : https://prove2.me/submissions/185d3582-71a7-4cdb-a63c-9d43eb2a04ef

import Definitions.hex_96.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerb
import Definitions.hex_64.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpAct
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_7f.hex_cc.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvB
import Definitions.hex_5e.hex_fd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvC
import Definitions.hex_b1.hex_52.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvPf
import Theorems.hex_9f.hex_6f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_harmInv_of_kill
import Theorems.hex_db.hex_1d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_HarmInvC_harm_kill_jet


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  Formalism.L2.Pj CIndFrFix
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (logOf)
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hA : ExpActOfSt) : HarmInvSt :=
  harmInv_of_kill (fun _ _ _ _ _ _ _ c _ _ _ _ k n D g g' β hβ hj a P hP hD =>
    HarmInvC.harm_kill_jet c k n D g g' β hβ hj a P hP hD) hA
end Formalism.MainNotions.ModuliIntegralCharts.H1
