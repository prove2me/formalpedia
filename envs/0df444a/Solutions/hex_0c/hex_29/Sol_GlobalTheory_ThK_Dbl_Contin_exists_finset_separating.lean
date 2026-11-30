-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Contin.exists_finset_separating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:51.451565+00:00
-- url     : https://prove2.me/submissions/90991e0f-9ade-4007-a746-6b8b25e38a7e

import Mathlib
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ee.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetSeparating

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Contin
namespace GlobalTheory.ThK.Dbl.Contin
theorem _root_.solution {M I : Type} [AddCommGroup M] [Module ℂ M]
    (V : Submodule ℂ M) [FiniteDimensional ℂ V] (ev : I → M →ₗ[ℂ] ℂ)
    (hsep : ∀ v ∈ V, (∀ i, ev i v = 0) → v = 0) :
    ∃ P : Finset I, ∀ v ∈ V, (∀ i ∈ P, ev i v = 0) → v = 0 := by
  classical
  let K : Finset I → Submodule ℂ V := fun P => ⨅ i ∈ P, LinearMap.ker ((ev i).comp V.subtype)
  have hK : ∀ P (v : V), v ∈ K P ↔ ∀ i ∈ P, ev i v = 0 := by
    intro P v; simp [K, Submodule.mem_iInf]
  obtain ⟨W, ⟨P, rfl⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule ℂ V))
    (Set.range K) ⟨K ∅, ∅, rfl⟩
  refine ⟨P, fun v hv h0 => ?_⟩
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, ev i v ≠ 0 := by
    by_contra h; push_neg at h; exact hne (hsep v hv h)
  refine hmin (K (insert i P)) ⟨_, rfl⟩ (lt_of_le_of_ne ?_ ?_)
  · intro w hw; rw [hK] at hw ⊢; intro j hj; exact hw j (Finset.mem_insert_of_mem hj)
  · intro heq
    have : (⟨v, hv⟩ : V) ∈ K P := (hK P _).2 h0
    rw [← heq, hK] at this
    exact hi (this i (Finset.mem_insert_self _ _))
end GlobalTheory.ThK.Dbl.Contin
