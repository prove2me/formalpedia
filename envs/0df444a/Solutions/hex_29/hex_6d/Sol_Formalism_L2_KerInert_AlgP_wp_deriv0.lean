-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.wp_deriv0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:43:44.153737+00:00
-- url     : https://prove2.me/submissions/afce4828-efea-4d4c-bc5c-646eeb69dd73

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_42.hex_00.Thm_Formalism_L2_Th1_E_AddThm_hasDerivAt_P
import Theorems.hex_a8.hex_86.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_hasDerivAt_P
import Theorems.hex_9a.hex_3d.Thm_Formalism_L2_Th1_F_PDeriv_hasDerivAt_P


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) {P : ℂ} (hP : P ∉ L.lattice) :
    deriv (fun z => L.weierstrassP (z + P)) 0 = L.derivWeierstrassP P := by
  have hP0 : (0 : ℂ) + P ∉ L.lattice := by rwa [zero_add]
  rw [((PDeriv.hasDerivAt_P L hP0).comp_add_const 0 P).deriv, zero_add]
end Formalism.L2.KerInert.AlgP
