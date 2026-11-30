-- Prove2me | solution 1 for Formalism.IndefR.Lift.iota_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:24:57.004194+00:00
-- url     : https://prove2.me/submissions/7bd40ea9-48a9-4551-a25a-60f253db9f74

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Lift
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
namespace Formalism.IndefR.Lift
theorem _root_.solution (dn : M →ₗ[ℂ] N) (V0 : Submodule ℂ M) (x : V0) :
    iota dn V0 (Submodule.Quotient.mk x) = dn x := rfl
end Formalism.IndefR.Lift
