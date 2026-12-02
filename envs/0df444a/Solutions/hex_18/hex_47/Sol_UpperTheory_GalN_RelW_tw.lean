-- Prove2me | solution 1 for UpperTheory.GalN.RelW.tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:37:32.440318+00:00
-- url     : https://prove2.me/submissions/1007f0ff-4e20-4f43-8a0d-6572dda77e23

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Theorems.hex_62.hex_c5.Thm_UpperTheory_GalN_RelA_tw
import Theorems.hex_78.hex_ba.Thm_UpperTheory_GalN_Spl_tw
import Theorems.hex_d3.hex_8a.Thm_UpperTheory_Lit_Car_RelA_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalN
namespace RelW
theorem _root_.solution {w : PlE H} {x y : A.LP w} (h : RelW N A x y) (s : ℝ) : RelW N A (A.lpTw x s) (A.lpTw y s) := by
  refine ⟨by rw [A.lpDim_tw, A.lpDim_tw, h.dim], fun σ hσ => by rw [A.inePol_tw _ _ σ hσ, A.inePol_tw _ _ σ hσ, h.ine σ hσ],
    fun k => by rw [h.n0 ((A.monomial_twist_iff _ _).1 k)], fun u c t γ hγ hm hs => ?_⟩
  have e : ∀ z : A.LP w, A.lpSum (A.lpTw z s) u = A.lpTw (A.lpSum z (A.lpTw u (-s))) s := fun z => by
    rw [A.lpTw_sum, A.lpTw_add, neg_add_cancel, A.lpTw_zero]
  rw [e] at hm hs ⊢
  rw [A.inePol_tw _ _ γ hγ] at hm
  have hs' := hs.tw (-s)
  rw [A.lpTw_add, add_neg_cancel, A.lpTw_zero] at hs'
  exact (h.spl _ c t γ hγ hm hs').tw s
end RelW
end UpperTheory.GalN
