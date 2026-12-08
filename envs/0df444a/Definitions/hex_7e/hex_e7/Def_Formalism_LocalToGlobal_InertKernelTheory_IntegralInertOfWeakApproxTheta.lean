-- Prove2me | Definitions.hex_7e.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApproxTheta
-- name    : Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApproxTheta
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T05:55:47.244486+00:00
-- url     : https://prove2.me/theorems/7ee73dc6-14ad-5967-9c7c-c8a5e9a1c137
-- title:
--   Integral Inert Of Weak Approx Theta
-- statement:
--   Definitions and structural lemmas for Integral Inert Of Weak Approx Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/IntegralInertOfWeakApproxTheta.lean

import Definitions.hex_fe.hex_b3.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmissibleEleventhInert
import Definitions.hex_b6.hex_c4.Def_Formalism_LocalToGlobal_InertKernelTheory_FinalB
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_37.hex_ce.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_OneCopyTh1SOfIsom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.KerInert
def WeakApproxOrthonormalBasesThetaAlgebraicity : Prop := WAPlaces ∧ OneCopyOrth ∧ IsomONB ∧ ThMMTransAlgPrime
end Formalism.L2.KerInert


