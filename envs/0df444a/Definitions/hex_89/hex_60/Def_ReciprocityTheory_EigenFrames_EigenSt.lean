-- Prove2me | Definitions.hex_89.hex_60.Def_ReciprocityTheory_EigenFrames_EigenSt
-- name    : ReciprocityTheory_EigenFrames_EigenSt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:37.437836+00:00
-- url     : https://prove2.me/theorems/8960d1a5-a6d6-5264-a45d-62c06c860b8e
-- title:
--   Eigen St
-- statement:
--   Definitions and structural lemmas for Eigen St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/EigenFrames/EigenSt.lean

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
open scoped BigOperators
open NumberField
namespace ReciprocityTheory.EigenFramesTheory
universe u v
open Classical in

def EigenFrameDual : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type u) [Field E] [NumberField E] (κ : Type v) [Fintype κ]
    (b : Module.Basis κ ℤ (𝓞 E)) (ι : ℂ ≃+* ℂ_[p]), ¬ (p : ℤ) ∣ NumberField.discr E →
  ∀ τ₀ : E →+* ℂ, ∃ r : κ → ℂ_[p], (∀ i, ‖r i‖ ≤ 1) ∧
    ∀ φ : E →+* ℂ, ∑ i, r i * ι (φ ((b i : 𝓞 E) : E)) = if φ = τ₀ then 1 else 0
end ReciprocityTheory.EigenFramesTheory


