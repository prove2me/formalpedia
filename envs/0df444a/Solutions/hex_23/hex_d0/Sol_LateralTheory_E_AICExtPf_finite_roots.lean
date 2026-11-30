-- Prove2me | solution 1 for LateralTheory.E.AICExtPf.finite_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:15:13.60058+00:00
-- url     : https://prove2.me/submissions/a6d22971-069e-41f0-bb77-84a0bc65ecd6

import Mathlib
import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
import Theorems.hex_fb.hex_04.Thm_LateralTheory_E_AICExtPf_eval_map_hom
import Theorems.hex_36.hex_67.Thm_LateralTheory_E_AICExtPf_adjoinRoot_of_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf
universe u
variable (R : Type u) [CommRing R]
namespace LateralTheory.E.AICExtPf
theorem _root_.solution (F : Finset (MonP R)) : ∃ (T : Type u) (_ : CommRing T) (φ : R →+* T),
    Function.Injective φ ∧ ∀ p ∈ F, ∃ a : T, (p.1.map φ).eval a = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨R, inferInstance, RingHom.id R, Function.injective_id, by simp⟩
  | insert q F _ ih =>
    obtain ⟨T, _, φ, hφ, hF⟩ := ih
    by_cases hT : Subsingleton T
    · refine ⟨T, inferInstance, φ, hφ, fun p _ => ⟨0, Subsingleton.elim _ _⟩⟩
    haveI : Nontrivial T := not_subsingleton_iff_nontrivial.1 hT
    set q' := q.1.map φ with hq'
    have hm : q'.Monic := q.2.1.map φ
    have hd : 0 < q'.natDegree := by rw [hq', q.2.1.natDegree_map]; exact q.2.2
    refine ⟨AdjoinRoot q', inferInstance, (AdjoinRoot.of q').comp φ,
      (adjoinRoot_of_injective q' hm hd).comp hφ, ?_⟩
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · refine ⟨AdjoinRoot.root q', ?_⟩
      rw [← Polynomial.map_map, eval_map, AdjoinRoot.eval₂_root]
    · obtain ⟨a, ha⟩ := hF p hp
      refine ⟨AdjoinRoot.of q' a, ?_⟩
      rw [← Polynomial.map_map, eval_map_hom, ha, map_zero]
end LateralTheory.E.AICExtPf
