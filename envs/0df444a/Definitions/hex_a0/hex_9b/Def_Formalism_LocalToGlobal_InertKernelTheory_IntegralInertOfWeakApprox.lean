-- Prove2me | Definitions.hex_a0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApprox
-- name    : Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApprox
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T06:47:42.388377+00:00
-- url     : https://prove2.me/theorems/a09b092d-07b7-56ba-bc5b-4f83fed53956
-- title:
--   Integral Inert Of Weak Approx
-- statement:
--   Definitions and structural lemmas for Integral Inert Of Weak Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/IntegralInertOfWeakApprox.lean

import Definitions.hex_7e.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApproxTheta
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.KerInert
def WeakApproxAndOrthonormalBases : Prop := WAPlaces ∧ OneCopyOrth ∧ IsomONB
end Formalism.L2.KerInert


