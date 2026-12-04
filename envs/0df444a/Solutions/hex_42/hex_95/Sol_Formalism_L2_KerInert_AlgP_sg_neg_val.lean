-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.sg_neg_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:03:51.329496+00:00
-- url     : https://prove2.me/submissions/15c3e79a-23ce-47fb-bf7b-d0c13d2aeeb4

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_83.hex_34.Thm_Formalism_L2_KerInert_AlgP_sg_neg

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
theorem _root_.solution (L : PeriodPair) (u : ℂ) : opU L (-u) (sgStar L) 0 = -opU L u (sgStar L) 0 := by
  rw [sg_neg, neg_zero]
end Formalism.L2.KerInert.AlgP
