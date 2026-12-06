-- Prove2me | solution 2 for GlobalTheory.IntTerm.Term.Gq_ptOf_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:24:21.366511+00:00
-- url     : https://prove2.me/submissions/236b3290-4b63-4729-9354-4383b5d9eff2

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_ad.hex_5d.Thm_GlobalTheory_IntTerm_LiesAt_Gq_eq
import Theorems.hex_b5.hex_03.Thm_GlobalTheory_IntTerm_Term_at_ptOf
import Theorems.hex_2d.hex_4e.Thm_GlobalTheory_IntTerm_Term_At_Gq_eq
import Theorems.hex_54.hex_f9.Thm_GlobalTheory_IntTerm_Term_Gq_ptOf_of_not_at
import Theorems.hex_3d.hex_bd.Thm_GlobalTheory_IntTerm_Transp_Gq_eq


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
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
open GlobalTheory.IntTerm.Term
variable (t : Term σ J T' g P)
variable {t}
variable (t)
namespace GlobalTheory.IntTerm.Term
theorem _root_.solution (hP : IsFrame σ J T P) {ζ : E} (hζ : ζ ≠ 0) (h : ζ * σ ζ = T * T') :
    Gq σ T T' (Formalism.MainNotions.S.ptMat t.ptOf) ≠ 0 ↔ t.G ≠ 0 ∧ t.At t.ptOf := by
  refine ⟨fun k => ?_, fun k => by rw [k.2.Gq_eq hP]; exact k.1⟩
  have a := t.at_ptOf (by_contra fun a => k (t.Gq_ptOf_of_not_at hP hζ h a))
  exact ⟨a.Gq_eq hP ▸ k, a⟩
end GlobalTheory.IntTerm.Term
