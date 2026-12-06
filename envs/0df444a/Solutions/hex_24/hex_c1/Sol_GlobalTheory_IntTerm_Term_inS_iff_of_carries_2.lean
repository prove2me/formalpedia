-- Prove2me | solution 2 for GlobalTheory.IntTerm.Term.inS_iff_of_carries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:24.106573+00:00
-- url     : https://prove2.me/submissions/ad97a27d-e7d0-4868-9cf7-01cb0d5c1330

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_40.hex_88.Thm_GlobalTheory_IntTerm_Term_Rep_inS_iff
import Theorems.hex_b3.hex_09.Thm_GlobalTheory_IntTerm_Move_transp
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_a9.hex_03.Thm_GlobalTheory_IntTerm_Transp_unip_iff
import Theorems.hex_6d.hex_81.Thm_GlobalTheory_IntTerm_inS_iff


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
theorem _root_.solution (hJ : IsUnit J.det) (hP : IsFrame σ J T P) {c' : Col σ J P}
    {γ : Matrix (Fin n) (Fin n) E} (h : t.Carries c' γ) : t.inS ↔ InS σ J P γ :=
  (Transp.unip_iff hJ (Move.transp hP h.2.2)).trans ⟨fun k => inS_iff.2 ⟨h.1, k⟩, fun k => (inS_iff.1 k).2⟩
end GlobalTheory.IntTerm.Term
