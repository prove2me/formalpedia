-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.nrm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:01:17.005542+00:00
-- url     : https://prove2.me/submissions/9b96283a-dccf-49d2-92b4-7404e226d55b

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_01.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_SgIterateEqSelf
import Theorems.hex_56.hex_b0.Thm_UpperTheory_ConvolutionTheory_Loc_sg_iterate_eq_self
import Theorems.hex_b3.hex_fe.Thm_UpperTheory_ConvolutionTheory_Loc_nrm_conj_iterate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Loc
variable {E : Type} [Field E] {n : ℕ}
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution {σ : E ≃+* E} {q : ℕ} (h : ∀ a, σ^[q] a = a) (δ x : GL (Fin n) E) :
    nrm σ q (x⁻¹ * δ * sg σ x) = x⁻¹ * nrm σ q δ * x := by
  rw [nrm_conj_iterate, sg_iterate_eq_self h]
end UpperTheory.ConvolutionTheory.Loc
