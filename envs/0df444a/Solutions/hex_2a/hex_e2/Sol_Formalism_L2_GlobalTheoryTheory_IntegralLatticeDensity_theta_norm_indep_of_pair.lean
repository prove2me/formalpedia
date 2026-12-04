-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_norm_indep_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:01:21.600158+00:00
-- url     : https://prove2.me/submissions/53617054-bed7-4c93-a659-2069bf745334

import Mathlib
import Definitions.hex_b8.hex_ae.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfInt
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Theorems.hex_80.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_arithmetic_hermitian_form
import Theorems.hex_8f.hex_38.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_LinkThIndep_of_arith__e47eec9de283


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkThIndep := LinkThIndep_of_arith' arithmetic_hermitian_form
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
