-- Prove2me | Definitions.hex_5a.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_LenEqZeroIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_LenEqZeroIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:04.000485+00:00
-- url     : https://prove2.me/theorems/5a304356-46af-587b-b4ce-cbee2795671e
-- title:
--   Len Eq Zero Iff
-- statement:
--   Definitions and structural lemmas for Len Eq Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/LenEqZeroIff.lean

import Definitions.hex_2c.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_ClassNumberThree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV TensorProduct
namespace UpperTheory.V.SmallClassNumbers
variable (Ω : Type) [Field Ω] [CharZero Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (e : ℕ)
def chi (g : Ω ≃ₐ[ℚ] Ω) : c.O := algebraMap ℤ_[l] c.O ((cyclotomicCharacter Ω l g.toRingEquiv ^ (-(e : ℤ)) : ℤ_[l]ˣ) : ℤ_[l])
def Vanish : Prop :=
  ∀ z : (Ω ≃ₐ[ℚ] Ω) → QO l c.O, Continuous z → (∀ g h, z (g * h) = z g + chi Ω l c e g • z h) →
    (∀ A : ValuationSubring Ω, A.valuation ((l * 2 : ℕ) : Ω) < 1 →
      ∃ m, ∀ g ∈ A.decompositionSubgroup ℚ, z g = chi Ω l c e g • m - m) →
    (∀ A : ValuationSubring Ω, ∃ m, ∀ g ∈ A.decompositionSubgroup ℚ, (∀ x, A.valuation x ≤ 1 → A.valuation (g x - x) < 1) →
      z g = chi Ω l c e g • m - m) →
    ∃ m, ∀ g, z g = chi Ω l c e g • m - m
def Large : Prop :=
  ∃ C A : ℕ, ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (e : ℕ), 1 ≤ e → Even e →
    ∀ (c : ∀ l : Nat.Primes, Coef l) (l : Nat.Primes), 5 ≤ (l : ℕ) → ¬ (l : ℕ) - 1 ∣ 2 * e → eO l (c l).O = 1 →
      C * ((e : ℝ) + 1) ^ A < Real.log (l : ℕ) → Vanish Ω l (c l) e
end UpperTheory.V.SmallClassNumbers
end


