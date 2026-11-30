-- Prove2me | solution 1 for GlobalTheory.DualUnit.dual_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:05:29.898438+00:00
-- url     : https://prove2.me/submissions/741ca84e-f909-46e1-8ac5-c12c42c97b96

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_89.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModN
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_DualUnit_exists_unit_of_perfect

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.DualUnit
namespace GlobalTheory.DualUnit
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ), 0 < N →
    ∀ T₁ T₂ : 𝓞 E →+ ℤ, (∀ c, T₁ (H.bar c) = - T₁ c) → (∀ c, T₂ (H.bar c) = - T₂ c) →
    (∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T₁ (c * d)) → ∃ b : 𝓞 E, c = N • b) →
    (∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T₂ (c * d)) → ∃ b : 𝓞 E, c = N • b) →
    ∃ μ ν : 𝓞 E, (∃ b : 𝓞 E, μ * ν - 1 = N • b) ∧ (∃ b : 𝓞 E, H.bar μ - μ = N • b) ∧
      ∀ c : 𝓞 E, (N : ℤ) ∣ T₁ (μ * c) - T₂ c := by
  intro E _ _ _ H N hN T₁ T₂ s₁ s₂ p₁ p₂
  have hbar : ∀ a, H.bar (H.bar a) = a := fun a => by
    have h1 := H.bar_eq (H.bar a)
    have h2 := H.bar_eq a
    apply RingOfIntegers.ext
    rw [h1, h2, IsCMField.complexConj_apply_apply]
  haveI : Finite (𝓞 E ⧸ Ideal.span {((N : ℕ) : 𝓞 E)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using hN.ne')
  exact exists_unit_of_perfect H.bar hbar N hN T₁ T₂ s₁ s₂ p₁ p₂
end GlobalTheory.DualUnit
