-- Prove2me | Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:40.261255+00:00
-- url     : https://prove2.me/theorems/5b92cf84-8634-5e47-af34-3e58167b6574
-- title:
--   Landherr CSA
-- statement:
--   Definitions and structural lemmas for Landherr CSA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LandherrCSA.lean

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
namespace GlobalTheory.HermCSA
open NumberField
open scoped TensorProduct
def IsUInv (F C : Type) [Field F] [NumberField F] [IsCMField F] [Ring C] [Algebra F C] (s : C →+ C) : Prop :=
  (∀ x y, s (x * y) = s y * s x) ∧ (∀ x, s (s x) = x) ∧
    ∀ a : F, s (algebraMap F C a) = algebraMap F C (IsCMField.complexConj F a)
def ext (C K : Type) [Ring C] [CommRing K] (s : C →+ C) : K ⊗[ℤ] C →ₗ[ℤ] K ⊗[ℤ] C :=
  LinearMap.lTensor K s.toIntLinearMap
def LandherrCSA : Prop :=
  ∀ (F C : Type) [Field F] [NumberField F] [IsCMField F] [Ring C] [Algebra F C] [FiniteDimensional F C]
    [Algebra.IsCentral F C] [IsSimpleRing C] (s : C →+ C), IsUInv F C s →
    ∀ A A' : C, IsUnit A → IsUnit A' → s A = A → s A' = A' →
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ (g : (ℚ_[ℓ] ⊗[ℤ] C)ˣ) (ν : ℚ_[ℓ]), ν ≠ 0 ∧
      (1 : ℚ_[ℓ]) ⊗ₜ A' = ν • (ext C ℚ_[ℓ] s (g : ℚ_[ℓ] ⊗[ℤ] C) * ((1 : ℚ_[ℓ]) ⊗ₜ A) * (g : ℚ_[ℓ] ⊗[ℤ] C))) →
    (∃ g : (ℝ ⊗[ℤ] C)ˣ, (1 : ℝ) ⊗ₜ A' = ext C ℝ s (g : ℝ ⊗[ℤ] C) * ((1 : ℝ) ⊗ₜ A) * (g : ℝ ⊗[ℤ] C)) →
    ∃ (g : Cˣ) (c : F), IsCMField.complexConj F c = c ∧ (∀ τ : F →+* ℂ, 0 < (τ c).re) ∧
      A' = algebraMap F C c * (s (g : C) * A * g)
end GlobalTheory.HermCSA


