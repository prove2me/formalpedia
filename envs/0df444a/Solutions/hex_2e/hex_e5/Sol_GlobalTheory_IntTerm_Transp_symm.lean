-- Prove2me | solution 1 for GlobalTheory.IntTerm.Transp.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:15:47.013116+00:00
-- url     : https://prove2.me/submissions/00de320a-a43a-42c2-a4a8-3a6204a04f86

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_7f.hex_4a.Thm_GlobalTheory_IntTerm_UO_inv
import Theorems.hex_a2.hex_c2.Thm_GlobalTheory_IntTerm_inS_inv
import Theorems.hex_1f.hex_fb.Thm_GlobalTheory_IntTerm_up_mul_inv
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_SgGlob_isUnit_det_of_isUn
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_SgGlob_latMap_mul
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_SgGlob_latMap_one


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
theorem _root_.solution (hJ : IsUnit J.det) (h : Transp σ J P Λ A Λ' B) : Transp σ J P Λ' B Λ A := by
  obtain ⟨s, hs, rfl, u, hu, rfl⟩ := h
  have l := Matrix.nonsing_inv_mul s (isUnit_det_of_isUn hJ hs.1)
  refine ⟨s⁻¹, inS_inv hJ hs, by rw [← latMap_mul, l, latMap_one], u⁻¹, UO_inv hu, ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, up_mul_inv hu.1, Matrix.mul_one, ← Matrix.mul_assoc, l, Matrix.one_mul]
end Transp
end GlobalTheory.IntTerm
