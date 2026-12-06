-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.Rep.sameFlag_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:11.622346+00:00
-- url     : https://prove2.me/submissions/db547eee-f5b6-415a-b1d3-b62bc38b65b3

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_42.hex_90.Thm_GlobalTheory_IntTerm_Transp_sameFlag_iff
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm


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
namespace GlobalTheory.IntTerm.Term
namespace Rep
theorem _root_.solution (h : t.Rep Λ A) (hJ : IsUnit J.det) : t.sameFlag ↔ SameFlag P A :=
  (Transp.sameFlag_iff hJ h).symm
end Rep
end GlobalTheory.IntTerm.Term
