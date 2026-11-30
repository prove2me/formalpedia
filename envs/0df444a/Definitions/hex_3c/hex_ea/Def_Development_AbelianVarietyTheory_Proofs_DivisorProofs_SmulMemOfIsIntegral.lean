-- Prove2me | Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:34:24.752137+00:00
-- url     : https://prove2.me/theorems/3ceac146-2c8a-4757-8b80-c539fae2232f
-- title:
--   Smul Mem Of Is Integral
-- statement:
--   Definitions and structural lemmas for Smul Mem Of Is Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemOfIsIntegral.lean

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieDisc
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def endLat (Λ : Submodule (𝓞 E) (Fin r → E)) : AddSubgroup (Matrix (Fin r) (Fin r) E) where
  carrier := {Y | ∀ x ∈ Λ, Y *ᵥ x ∈ Λ}
  zero_mem' x _ := by simp
  add_mem' {Y Z} hY hZ x hx := by rw [add_mulVec]; exact Λ.add_mem (hY x hx) (hZ x hx)
  neg_mem' {Y} hY x hx := by rw [neg_mulVec]; exact Λ.neg_mem (hY x hx)
def IsSkew (G Y : Matrix (Fin r) (Fin r) E) : Prop :=
  ∀ u w, herm G (Y *ᵥ u) w + herm G u (Y *ᵥ w) = 0
def skewLat (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) :
    AddSubgroup (Matrix (Fin r) (Fin r) E) where
  carrier := {Y | IsSkew G Y ∧ Y ∈ endLat Λ}
  zero_mem' := ⟨fun u w => by simp [herm, cc], (endLat Λ).zero_mem⟩
  add_mem' {Y Z} hY hZ := by
    refine ⟨fun u w => ?_, (endLat Λ).add_mem hY.2 hZ.2⟩
    have h1 := hY.1 u w
    have h2 := hZ.1 u w
    simp only [herm, cc, add_mulVec, Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib] at h1 h2 ⊢
    linear_combination h1 + h2
  neg_mem' {Y} hY := by
    refine ⟨fun u w => ?_, (endLat Λ).neg_mem hY.2⟩
    have h1 := hY.1 u w
    simp only [herm, cc, neg_mulVec, Pi.neg_apply, map_neg, neg_mul, mul_neg, Finset.sum_neg_distrib] at h1 ⊢
    linear_combination -h1
def hAdj (G Y : Matrix (Fin r) (Fin r) E) : Matrix (Fin r) (Fin r) E := (G⁻¹ * Yᵀ * G).map cc
def imLat (E : Type) [Field E] [NumberField E] [IsCMField E] : AddSubgroup E where
  carrier := {a | IsIntegral ℤ a ∧ cc a = -a}
  zero_mem' := ⟨isIntegral_zero, by simp [cc]⟩
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, by simp only [cc, map_add] at ha hb ⊢; rw [ha.2, hb.2, neg_add]⟩
  neg_mem' {a} ha := ⟨ha.1.neg, by simp only [cc, map_neg] at ha ⊢; rw [ha.2]⟩
def trProj (Y : Matrix (Fin r) (Fin r) E) : Matrix (Fin r) (Fin r) E :=
  Y - (Y.trace / r) • (1 : Matrix (Fin r) (Fin r) E)
def dualLie (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) :
    AddSubgroup (Matrix (Fin r) (Fin r) E) where
  carrier := {Y | Y.trace = 0 ∧ (∀ u w, herm G (Y *ᵥ u) w + herm G u (Y *ᵥ w) = 0) ∧
    ∀ X ∈ lieLat G Λ, IsIntegral ℤ (Matrix.trace (X * Y))}
  zero_mem' := ⟨by simp, fun u w => by simp [herm, cc], fun X _ => by simpa using isIntegral_zero⟩
  add_mem' {Y Z} hY hZ := by
    refine ⟨by rw [trace_add, hY.1, hZ.1, add_zero], fun u w => ?_, fun X hX => ?_⟩
    · have h1 := hY.2.1 u w
      have h2 := hZ.2.1 u w
      simp only [herm, cc, add_mulVec, Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib] at h1 h2 ⊢
      linear_combination h1 + h2
    · rw [Matrix.mul_add, trace_add]; exact (hY.2.2 X hX).add (hZ.2.2 X hX)
  neg_mem' {Y} hY := by
    refine ⟨by rw [trace_neg, hY.1, neg_zero], fun u w => ?_, fun X hX => ?_⟩
    · have h1 := hY.2.1 u w
      simp only [herm, cc, neg_mulVec, Pi.neg_apply, map_neg, neg_mul, mul_neg, Finset.sum_neg_distrib] at h1 ⊢
      linear_combination -h1
    · rw [Matrix.mul_neg, trace_neg]; exact (hY.2.2 X hX).neg
end GlobalTheory.LieDisc


