-- Prove2me | solution 1 for Formalism.L2.KerInert.integral_inert_of_weakApprox_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:48:26.674249+00:00
-- url     : https://prove2.me/submissions/dbf87a96-4a4c-4a28-a9ca-6a2ca59ec81c

import Definitions.hex_fe.hex_b3.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmissibleEleventhInert
import Definitions.hex_b6.hex_c4.Def_Formalism_LocalToGlobal_InertKernelTheory_FinalB
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_37.hex_ce.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_OneCopyTh1SOfIsom
import Definitions.hex_7e.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApproxTheta
import Theorems.hex_e4.hex_0b.Thm_Formalism_L2_KerInert_factsB_of
import Theorems.hex_a3.hex_91.Thm_Formalism_L2_KerInert_intInert_ofB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.KerInert
theorem _root_.solution (h : WeakApproxOrthonormalBasesThetaAlgebraicity) : IntInert := intInert_ofB (factsB_of h)
end Formalism.L2.KerInert
