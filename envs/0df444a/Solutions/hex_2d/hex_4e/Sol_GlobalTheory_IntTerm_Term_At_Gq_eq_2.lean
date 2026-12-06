-- Prove2me | solution 2 for GlobalTheory.IntTerm.Term.At.Gq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:04.674231+00:00
-- url     : https://prove2.me/submissions/f3138d7f-86af-4db1-9d0c-31041d2d581f

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_28.hex_15.Thm_GlobalTheory_IntTerm_normOf_eq
import Theorems.hex_ad.hex_5d.Thm_GlobalTheory_IntTerm_LiesAt_Gq_eq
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
namespace At
theorem _root_.solution {t : Term σ J T' g P} {w : Formalism.MainNotions.S.Point E (r + 1)} (h : t.At w) (hP : IsFrame σ J T P) :
    Gq σ T T' (Formalism.MainNotions.S.ptMat w) = t.G := by
  rw [Term.G, normOf_eq hP]; exact LiesAt.Gq_eq h T T'
end At
end GlobalTheory.IntTerm.Term
