-- Prove2me | solution 1 for GlobalTheory.T.finiteAdelicDatum_rationalInvariance_of_kernelChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:10:11.236475+00:00
-- url     : https://prove2.me/submissions/6f41537b-d336-407d-9353-ac1935de1065

import Mathlib
import Definitions.hex_05.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChain
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChainStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_4c.hex_46.Thm_GlobalTheory_RatPt_ratLaw_of_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → (∀ i hi, PtAway A a i hi) → RatLaw A a) := by
  first | exact @GlobalTheory.RatPt.ratLaw_of_tie | exact GlobalTheory.RatPt.ratLaw_of_tie | (intros; apply GlobalTheory.RatPt.ratLaw_of_tie <;> assumption)
end _root_.GlobalTheory.T
