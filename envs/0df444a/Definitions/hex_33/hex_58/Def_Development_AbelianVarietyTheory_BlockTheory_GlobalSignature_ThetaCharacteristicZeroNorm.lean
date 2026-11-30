-- Prove2me | Definitions.hex_33.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaCharacteristicZeroNorm
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaCharacteristicZeroNorm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:39:19.455995+00:00
-- url     : https://prove2.me/theorems/3358f2a8-db12-5a79-ac21-b9c8a5fa84e0
-- title:
--   Theta Characteristic Zero Norm
-- statement:
--   Definitions and structural lemmas for Theta Characteristic Zero Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/ThetaCharacteristicZeroNorm.lean

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaCharacteristicZeroNorm
open Complex GlobalTheory.Glob.IntegralWittCoefficients
def thetaChar (a b : Fin 2) (z τ : ℂ) : ℂ :=
  cexp ((Real.pi : ℂ) * I * ((a : ℕ) : ℂ) ^ 2 * τ / 4 +
      (Real.pi : ℂ) * I * ((a : ℕ) : ℂ) * (z + ((b : ℕ) : ℂ) / 2)) *
    jacobiTheta₂ (z + (((a : ℕ) : ℂ) * τ + ((b : ℕ) : ℂ)) / 2) τ
def IsEvenChar (c : Fin 2 × Fin 2) : Prop := c ≠ (1, 1)
def IsLatticeOf (Λ : AddSubgroup ℂ) (ω₁ τ : ℂ) : Prop :=
  ∀ w : ℂ, w ∈ Λ ↔ ∃ m n : ℤ, w = ω₁ * ((m : ℂ) + (n : ℂ) * τ)
def ThetaZeroNorm : Prop :=
  ∀ (Λ : AddSubgroup ℂ) (ω₁ τ t₀ : ℂ), ω₁ ≠ 0 → 0 < τ.im → IsLatticeOf Λ ω₁ τ →
    t₀ ∉ Λ → 2 * t₀ ∈ Λ →
      (∃! c : Fin 2 × Fin 2, IsEvenChar c ∧ thetaChar c.1 c.2 (t₀ / ω₁) τ = 0) ∧
      ∀ c : Fin 2 × Fin 2, IsEvenChar c → thetaChar c.1 c.2 (t₀ / ω₁) τ = 0 →
        0 < normSq1 Λ (th0 Λ t₀) ∧
        (normSq1 Λ (th0 Λ t₀))⁻¹ = Real.sqrt (2 * τ.im) * ‖thetaChar c.1 c.2 0 τ‖ ^ 2
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaCharacteristicZeroNorm


