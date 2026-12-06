-- Prove2me | solution 1 for GlobalTheory.PtEx.det_Zhat_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:17.454904+00:00
-- url     : https://prove2.me/submissions/f4ebba3c-e32e-42a9-b495-7ae73a0c5b71

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_b1.hex_c2.Thm_GlobalTheory_IntTerm_isHermU_gram
import Theorems.hex_28.hex_15.Thm_GlobalTheory_IntTerm_normOf_eq
import Theorems.hex_1a.hex_9d.Thm_GlobalTheory_PtEx_det_ne_zero_of_signature
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IntTerm
section Basic
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
namespace Term
variable (t : Term σ J T' g P)
end Term
end Basic
end GlobalTheory.IntTerm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
open Formalism.BasicNotions
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}
theorem solution (t : RecTerm D u u') (hG : t.G ≠ 0) : t.Zhat.det ≠ 0 := by
  obtain ⟨τ⟩ : Nonempty (D.host.E →+* ℂ) := inferInstance
  have hs := D.sp.Y_sig 0 τ
  rw [D.sp.baseSpace_signature_eq τ] at hs
  rw [Term.G, normOf_eq (isFrame_recFrame D u)] at hG
  exact det_ne_zero_of_signature (D.sp.cm.cmUnram.2.1 τ) (isHermU_gram _).1 hs (by simp) (by simp)
    (isFrame_recFrame D u) t.adm.1.1 hG
