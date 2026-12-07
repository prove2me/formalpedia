-- Prove2me | solution 2 for GlobalTheory.IntTerm.mem_defLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:42:02.203581+00:00
-- url     : https://prove2.me/submissions/4b2da6d1-e1e0-4937-a523-f79058f35494

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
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
theorem solution (x : Fin n → E) :
    x ∈ defLat g Λ P P' ↔ x ∈ Λ ∧ (g : E) • x ∈ frameLat P ⊔ frameLat P' := by 
  exact Iff.rfl
