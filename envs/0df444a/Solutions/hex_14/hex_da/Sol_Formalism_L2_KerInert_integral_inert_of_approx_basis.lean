-- Prove2me | solution 1 for Formalism.L2.KerInert.integral_inert_of_approx_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:48:37.863499+00:00
-- url     : https://prove2.me/submissions/5ce4cfa6-93ea-4d8c-b1c5-68ac11f7fe49

import Definitions.hex_a0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApprox
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Definitions.hex_bd.hex_0f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMIsom
import Definitions.hex_ff.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMConj
import Definitions.hex_49.hex_ec.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BlockFourfoldHOneEqHOne
import Definitions.hex_75.hex_f7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConjugationFixedClosure
import Definitions.hex_50.hex_1f.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfApproxBasis
import Theorems.hex_ef.hex_12.Thm_Formalism_L2_KerInert_isomONB_ofLB
import Theorems.hex_da.hex_cf.Thm_Formalism_L2_KerInert_integral_inert_of_weakApprox
import Theorems.hex_4f.hex_e3.Thm_Formalism_L2_KerInert_one_theta_orthonormal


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
theorem _root_.solution (hWA : WAPlaces) (hLB : LocBasisMM) : IntInert :=
  integral_inert_of_weakApprox ⟨hWA, one_theta_orthonormal, isomONB_ofLB hLB⟩
end Formalism.L2.KerInert
