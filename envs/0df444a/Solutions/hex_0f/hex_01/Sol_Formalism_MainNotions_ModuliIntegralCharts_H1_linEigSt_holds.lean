-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.linEigSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:28.791734+00:00
-- url     : https://prove2.me/submissions/db7c12f3-8f64-4972-84e6-0eb3b2fa1f04

import Definitions.hex_0f.hex_72.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpOfPf
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_c7.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEigPf
import Theorems.hex_65.hex_f1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_linEig_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution : LinEigSt := LinEig.linEig_holds
end Formalism.MainNotions.ModuliIntegralCharts.H1
