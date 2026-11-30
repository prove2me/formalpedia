-- Prove2me | solution 1 for Formalism.QuantumDeterminants.capelli_central_conjugated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T19:51:08.01419+00:00
-- url     : https://prove2.me/submissions/dd27b7d0-2901-409b-ba88-6208af570007

import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_9a.hex_e4.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOCentral
import Definitions.hex_d2.hex_e5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOLeft
import Definitions.hex_52.hex_b1.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_CapelliHighestWeightConjugated
import Theorems.hex_f9.hex_89.Thm_Formalism_QuantumDeterminants_capCentralH_of
import Theorems.hex_2f.hex_e1.Thm_Formalism_QuantumDeterminants_gl_relation_adjoint_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.QuantumDeterminants
theorem _root_.solution : CapCentralH := capCentralH_of gl_relation_adjoint_holds
end Formalism.QuantumDeterminants
