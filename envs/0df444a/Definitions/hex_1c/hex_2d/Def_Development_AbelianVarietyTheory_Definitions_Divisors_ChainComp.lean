-- Prove2me | Definitions.hex_1c.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChainComp
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ChainComp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:42:24.916002+00:00
-- url     : https://prove2.me/theorems/1c2dc7a7-c829-51b2-ad5c-ba3a2637a078
-- title:
--   Chain Comp
-- statement:
--   Definitions and structural lemmas for Chain Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ChainComp.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SSG
def stdStep {C : Type} [CommRing C] (ϖ : C) {n : ℕ} (i : Fin n) : (Fin n → C) →ₗ[C] (Fin n → C) where
  toFun v j := if j = i then ϖ * v j else v j
  map_add' v w := by
    funext j
    by_cases h : j = i <;> simp [h, mul_add]
  map_smul' c v := by
    funext j
    by_cases h : j = i <;> simp [h, smul_eq_mul, mul_left_comm]
structure LMPoint (C : Type) [CommRing C] (ϖ : C) (n : ℕ) [NeZero n] where

  ℓ : Fin n → Submodule C (Fin n → C)

  line : ∀ i, ∃ v : Fin n → C, ℓ i = Submodule.span C {v} ∧ Ideal.span (Set.range v) = ⊤

  step : ∀ i, (ℓ i).map (stdStep ϖ i) ≤ ℓ (i + 1)
def LMPoint.worst {C : Type} [CommRing C] (n : ℕ) [NeZero n] : LMPoint C 0 n where
  ℓ i := Submodule.span C {Pi.single i 1}
  line i := ⟨Pi.single i 1, rfl, by
    rw [eq_top_iff, ← Ideal.span_singleton_one]
    exact Ideal.span_mono (by rintro _ rfl; exact ⟨i, by simp⟩)⟩
  step i := by
    rw [Submodule.map_span, Set.image_singleton]
    have : stdStep (0 : C) i (Pi.single i 1) = 0 := by
      funext j; by_cases h : j = i <;> simp [stdStep, h]
    rw [this, Submodule.span_singleton_eq_bot.2 rfl]
    exact bot_le
def chainComp {C : Type} [CommRing C] {n : ℕ} {M : Fin (n + 1) → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module C (M i)]
    (f : ∀ i : Fin n, M i.castSucc →ₗ[C] M i.succ) : ∀ i : Fin (n + 1), M 0 →ₗ[C] M i :=
  Fin.induction LinearMap.id (fun i g => f i ∘ₗ g)
end GlobalTheory.SSG
end


