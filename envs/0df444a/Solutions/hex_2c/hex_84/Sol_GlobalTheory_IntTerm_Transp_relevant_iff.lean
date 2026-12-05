-- Prove2me | solution 1 for GlobalTheory.IntTerm.Transp.relevant_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:58.554482+00:00
-- url     : https://prove2.me/submissions/bef5328b-743b-4e8f-aaa7-37942a4c5340

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_64.hex_71.Thm_GlobalTheory_IntTerm_Relevant_mul
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_IntTerm_Relevant_isom
import Theorems.hex_b3.hex_d7.Thm_GlobalTheory_IntTerm_LiesAt_mul
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_6d.hex_81.Thm_GlobalTheory_IntTerm_inS_iff
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_IntTerm_up_inv
import Theorems.hex_1f.hex_fb.Thm_GlobalTheory_IntTerm_up_mul_inv
import Theorems.hex_f9.hex_4f.Thm_GlobalTheory_SgGlob_IsoRig_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r g : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' A B C : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ Λ' Λ'' M : Submodule (𝓞 E) (Fin n → E)} {T T' : E}
namespace GlobalTheory.IntTerm
namespace Transp
theorem _root_.solution (hJ : IsUnit J.det) (h : Transp σ J P Λ A Λ' B) :
    Relevant σ J P B ↔ Relevant σ J P A := by
  have k {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {A B : Matrix (Fin n) (Fin (r + 1)) E}
      (h : Transp σ J P Λ A Λ' B) (hA : Relevant σ J P A) : Relevant σ J P B := by
    obtain ⟨s, hs, -, u, hu, rfl⟩ := h
    obtain ⟨h1, a, ha, e⟩ := inS_iff.1 hs
    have := (hA.isom hJ h1).mul (up_inv ha) hu.1
    rwa [e, Matrix.mul_assoc P, up_mul_inv ha, Matrix.mul_one] at this
  exact ⟨k (h.symm hJ), k h⟩
end Transp
end GlobalTheory.IntTerm
