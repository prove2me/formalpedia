-- Prove2me | solution 1 for CrystallineSemistableComparison.P.upTo_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:15:20.78328+00:00
-- url     : https://prove2.me/submissions/5ed0e1a9-de52-436c-97af-cf4c530c2738

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {M : Type w} {N : Type w'} {P : Type w''} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P) (s s' : R), (UpTo s f → UpTo s' g → UpTo (s * s') (g ∘ₗ f)) ∧ (UpTo s f → UpTo s' (g ∘ₗ f) → UpTo (s * s') g) ∧ (UpTo s g → UpTo s' (g ∘ₗ f) → UpTo (s * s') f) ∧ (UpTo s f → UpTo (s * s') f) ∧ (UpTo (1 : R) f ↔ Function.Bijective f) := by
  intro R _ M N P _ _ _ _ _ _ f g s s'
  refine ⟨fun hf hg => ⟨fun x hx => ?_, fun z => ?_⟩, fun hf hg => ⟨fun y hy => ?_, fun z => ?_⟩,
    fun hg hf => ⟨fun x hx => ?_, fun y => ?_⟩, fun hf => ⟨fun x hx => ?_, fun y => ?_⟩, ⟨fun h => ⟨?_, fun y => ?_⟩, fun h => ⟨fun x hx => ?_, fun y => ?_⟩⟩⟩
  · rw [mul_smul]
    exact hf.1 _ (by rw [map_smul]; exact hg.1 _ hx)
  · obtain ⟨y, hy⟩ := hg.2 z
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, by rw [LinearMap.comp_apply, hx, map_smul, hy, mul_smul]⟩
  · obtain ⟨x, hx⟩ := hf.2 y
    have := hg.1 x (by rw [LinearMap.comp_apply, hx, map_smul, hy, smul_zero])
    rw [mul_comm, mul_smul, ← hx, ← map_smul, this, map_zero]
  · obtain ⟨x, hx⟩ := hg.2 z
    exact ⟨s • f x, by rw [map_smul, mul_smul]; exact congrArg _ hx⟩
  · rw [mul_smul, hf.1 x (by rw [LinearMap.comp_apply, hx, map_zero]), smul_zero]
  · obtain ⟨x, hx⟩ := hf.2 (g y)
    have := hg.1 (f x - s' • y) (by rw [map_sub, map_smul, sub_eq_zero]; exact hx)
    rw [smul_sub, sub_eq_zero] at this
    exact ⟨s • x, by rw [map_smul, this, mul_smul]⟩
  · rw [mul_comm, mul_smul, hf.1 x hx, smul_zero]
  · obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨s' • x, by rw [map_smul, hx, mul_comm, mul_smul]⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    simpa using h.1 x hx
  · simpa using h.2 y
  · rw [one_smul]; exact h.1 (hx.trans (map_zero f).symm)
  · simpa using h.2 y
end CrystallineSemistableComparison.P
