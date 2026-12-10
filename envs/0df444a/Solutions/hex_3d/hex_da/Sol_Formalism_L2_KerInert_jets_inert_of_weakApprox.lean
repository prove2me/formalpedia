-- Prove2me | solution 1 for Formalism.L2.KerInert.jets_inert_of_weakApprox
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:48:37.636476+00:00
-- url     : https://prove2.me/submissions/2f237db6-d620-4218-8ced-2322ba2fd806

import Definitions.hex_7e.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApproxTheta
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Definitions.hex_a0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApprox
import Theorems.hex_da.hex_cf.Thm_Formalism_L2_KerInert_integral_inert_of_weakApprox
import Theorems.hex_93.hex_f8.Thm_Formalism_L2_KerInert_MMOnb_globONB_of
import Theorems.hex_43.hex_0d.Thm_Formalism_L2_KerInert_jetsInert_of_int
import Theorems.hex_dd.hex_20.Thm_Formalism_L2_KerInert_orthBasisExists_of
import Theorems.hex_51.hex_c1.Thm_Formalism_L2_KerInert_weakApprox_of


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
theorem _root_.solution (h : WeakApproxAndOrthonormalBases) (hJ : PhiJetInt) : JetsInert :=
  jetsInert_of_int (integral_inert_of_weakApprox h) (orthBasisExists_of (MMOnb.globONB_of h.2.1) (weakApprox_of h.1)) hJ
end Formalism.L2.KerInert
