-- Prove2me | solution 1 for GlobalTheory.finrank_inf_ker_add_one_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:13:10.383695+00:00
-- url     : https://prove2.me/submissions/a7c195be-476b-49af-ba06-01fe8b8113e7

import Mathlib
import Definitions.hex_bc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfKerAddOneOfNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module
namespace GlobalTheory
theorem _root_.solution (K : Type) [Field K] (r : ℕ)
    (V : Submodule K (Fin r → K)) (f : (Fin r → K) →ₗ[K] K) (h : ∃ v ∈ V, f v ≠ 0) :
    Module.finrank K (V ⊓ LinearMap.ker f : Submodule K (Fin r → K)) + 1 =
      Module.finrank K V := by
  obtain ⟨v, hv, hfv⟩ := h
  have hrange : LinearMap.range (f.domRestrict V) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    refine ⟨(c / f v) • ⟨v, hv⟩, ?_⟩
    simp [LinearMap.domRestrict_apply, div_mul_cancel₀ _ hfv]
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V)
  rw [hrange, finrank_top, Module.finrank_self] at h1
  have hker : LinearMap.ker (f.domRestrict V) = Submodule.comap V.subtype (LinearMap.ker f) := by
    ext x; simp [LinearMap.domRestrict_apply]
  have h2 : Module.finrank K (LinearMap.ker (f.domRestrict V)) =
      Module.finrank K (V ⊓ LinearMap.ker f : Submodule K (Fin r → K)) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq, hker]
  omega
end GlobalTheory
