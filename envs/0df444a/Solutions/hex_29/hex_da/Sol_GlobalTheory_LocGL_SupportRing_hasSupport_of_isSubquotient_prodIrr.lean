-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.hasSupport_of_isSubquotient_prodIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:04:41.519294+00:00
-- url     : https://prove2.me/submissions/48a15ac6-83bd-4005-8414-83c3e877666f

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_20.hex_b8.Thm_GlobalTheory_LocGL_SupportRing_clsGL_of_pos
import Theorems.hex_19.hex_22.Thm_GlobalTheory_LocGL_SupportRing_pos_bas
import Theorems.hex_86.hex_71.Thm_GlobalTheory_LocGL_SupportRing_pos_prod_sub
import Theorems.hex_b1.hex_e3.Thm_GlobalTheory_LocGL_SupportRing_pc_sum
import Theorems.hex_1a.hex_64.Thm_GlobalTheory_LocGL_SupportRing_prodIrr_cls
import Theorems.hex_8c.hex_3d.Thm_GlobalTheory_LocGL_SupportRing_pos_pc_sub
import Theorems.hex_da.hex_a1.Thm_GlobalTheory_LocGL_SupportRing_hasSupport_of_coef_ne
import Theorems.hex_80.hex_fd.Thm_GlobalTheory_LocGL_HasSupport_isCusp
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth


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
theorem _root_.solution (hΨ : IsProductIso k Ψ) {c N : ℕ} {y : Fin c → IrrGL k}
    {hd : ∑ a, (y a).1 = N} {t : Fin c → Multiset (IrrGL k)} (ht : ∀ a, HasSupport (y a).rep (t a))
    {π : Representation ℂ (GL (Fin N) k) V} (hi : π.IsIrreducible) (h : IsSubquotient π (prodIrr y hd)) :
    HasSupport π (∑ a, t a) := by
  have hs : IsSmooth π := h.isSmooth (isSmooth_prodIrr y hd)
  obtain ⟨hp, ep⟩ := prodIrr_cls hΨ y hd
  have h1 : ∀ a, Pos Ψ (pc Ψ (t a) - bas Ψ (y a)) := fun a => by
    have := pos_pc_sub (Ψ := Ψ) hΨ (ht a) (y a).2.rep.smooth (y a).2.rep.irr
    rwa [IrrGL.of_rep] at this
  have h2 := (pos_prod_sub hΨ Finset.univ (fun a => pos_bas (y a)) h1).2
  rw [← pc_sum, ← ep] at h2
  refine hasSupport_of_coef_ne hΨ (fun z hz => ?_) hs hi (ne_of_gt ?_)
  · obtain ⟨a, -, ha⟩ := Multiset.mem_sum.1 hz
    exact (ht a).isCusp ha
  · have h3 := h2 (IrrGL.of π hs hi)
    rw [map_sub, Ψ.symm_apply_apply, Finsupp.sub_apply] at h3
    have h4 := clsGL_of_pos hp hs hi h
    omega
end GlobalTheory.LocGL.SupportRing
