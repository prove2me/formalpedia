-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.prodIrr_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:25:33.393987+00:00
-- url     : https://prove2.me/submissions/ac5ee1ae-8669-4a21-8783-e71bb29f9210

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_32.hex_38.Thm_GlobalTheory_LocGL_SupportRing_bas_eq
import Theorems.hex_7e.hex_07.Thm_GlobalTheory_LocGL_SupportRing_multiProd_cls
import Theorems.hex_af.hex_05.Thm_GlobalTheory_SmGL_IrrRep_hasFiniteLength
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.SupportRing
open GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {A : Type 1} [CommRing A] {Ψ : GrothGL k ≃+ A}
namespace GlobalTheory.LocGL.SupportRing
theorem _root_.solution (hΨ : IsProductIso k Ψ) {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) :
    ∃ hp : HasFiniteLength (prodIrr x hd), Ψ (clsGL (prodIrr x hd) hp) = ∏ a, bas Ψ (x a) := by
  obtain ⟨hp, e⟩ := multiProd_cls hΨ hd (fun a => (x a).rep) (fun a => (x a).2.rep.smooth)
    (fun a => (x a).2.rep.hasFiniteLength)
  exact ⟨hp, e.trans (Finset.prod_congr rfl fun a _ => (bas_eq _ _).symm)⟩
end GlobalTheory.LocGL.SupportRing
