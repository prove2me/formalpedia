-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.frame_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:31:41.814187+00:00
-- url     : https://prove2.me/submissions/721d1d41-626f-4bf2-bf5f-91e499b624c0

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_a0.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_IsSec_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution {L : Lat ξ E} {r : ℕ} {b : Fin r → E} {q : Cpt ξ} (hb : L.IsFrameAt b q)
    {β : Fin r → Module.Dual Ω E} (hβ : ∀ k l, β k (b l) = if k = l then 1 else 0) {e : E} (he : e ∈ L q) :
    (∀ k, β k e ∈ regAt ξ q) ∧ e = ∑ k, β k e • b k := by
  rw [hb.2] at he
  induction he using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, rfl⟩ := hv
    refine ⟨fun k => ?_, ?_⟩
    · rw [hβ]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · simp [hβ]
  | zero => simp [zero_mem]
  | add u v _ _ hu hv =>
    refine ⟨fun k => ?_, ?_⟩
    · rw [map_add]
      exact add_mem (hu.1 k) (hv.1 k)
    · simp only [map_add, add_smul, Finset.sum_add_distrib]
      rw [← hu.2, ← hv.2]
  | smul a v _ hv =>
    have e' : ∀ k, β k (a • v) = (a : Ω) * β k v := fun k => by
      show β k ((a : Ω) • v) = _
      rw [map_smul, smul_eq_mul]
    refine ⟨fun k => ?_, ?_⟩
    · rw [e']
      exact mul_mem a.2 (hv.1 k)
    · simp only [e', mul_smul]
      rw [← Finset.smul_sum, ← hv.2]
      rfl
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
