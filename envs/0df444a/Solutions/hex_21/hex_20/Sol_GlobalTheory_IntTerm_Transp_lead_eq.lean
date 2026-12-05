-- Prove2me | solution 1 for GlobalTheory.IntTerm.Transp.lead_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:38.670552+00:00
-- url     : https://prove2.me/submissions/f6f99477-47de-4d85-ab30-205d473306e0

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_bc.hex_17.Thm_GlobalTheory_IntTerm_Transp_pairM_eq
import Theorems.hex_79.hex_16.Thm_GlobalTheory_IntTerm_lead_lo_mul
import Theorems.hex_8d.hex_83.Thm_GlobalTheory_IntTerm_lead_mul_up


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
theorem _root_.solution (h : Transp σ J P Λ A Λ' B) (l : ℕ) (hl : l ≤ r + 1) :
    SgAlg.lead (pairM σ J B P) l hl = SgAlg.lead (pairM σ J A P) l hl := by
  obtain ⟨a, u, ha, hu, e⟩ := h.pairM_eq
  rw [e, lead_mul_up _ hu, lead_lo_mul _ ha]
end Transp
end GlobalTheory.IntTerm
