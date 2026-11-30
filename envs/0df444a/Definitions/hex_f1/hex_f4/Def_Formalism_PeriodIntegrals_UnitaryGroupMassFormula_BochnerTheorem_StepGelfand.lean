-- Prove2me | Definitions.hex_f1.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_StepGelfand
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_StepGelfand
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:00:21.331027+00:00
-- url     : https://prove2.me/theorems/f1f47228-3323-5d6a-ab17-45dde44e7163
-- title:
--   Step Gelfand
-- statement:
--   Definitions and structural lemmas for Step Gelfand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/StepGelfand.lean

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
open MeasureTheory ComplexConjugate ComplexOrder
namespace PI.Bochner
def PD {Γ : Type} [AddCommGroup Γ] (φ : Γ → ℂ) : Prop :=
  ∀ (N : ℕ) (g : Fin N → Γ) (c : Fin N → ℂ),
    0 ≤ ∑ i, ∑ j, c i * conj (c j) * φ (g i - g j)
def StepGNS : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] (φ : Γ → ℂ), PD φ →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (U : Γ → H →L[ℂ] H) (ξ : H),
      U 0 = 1 ∧ (∀ a b, U (a + b) = U a * U b) ∧ (∀ a, star (U a) = U (-a)) ∧
        ∀ γ, φ γ = inner ℂ ξ (U γ ξ)
def StepAlg : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Γ → H →L[ℂ] H) (ξ : H),
    U 0 = 1 → (∀ a b, U (a + b) = U a * U b) → (∀ a, star (U a) = U (-a)) →
    ∃ (A : Type) (_ : CommCStarAlgebra A) (u : Multiplicative Γ →* unitary A) (ω : A →ₗ[ℂ] ℂ),
      (∀ a, 0 ≤ ω (star a * a)) ∧
        ∀ γ : Γ, ω (u (Multiplicative.ofAdd γ) : A) = inner ℂ ξ (U γ ξ)
def StepRiesz : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (Λ : C(X, ℂ) →ₗ[ℂ] ℂ), (∀ f, 0 ≤ Λ (star f * f)) →
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℂ), Λ f = ∫ x, f x ∂μ
def StepGelfand : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] (A : Type) [CommCStarAlgebra A]
    (u : Multiplicative Γ →* unitary A) (ω : A →ₗ[ℂ] ℂ), (∀ a, 0 ≤ ω (star a * a)) →
    letI : TopologicalSpace (Multiplicative Γ) := ⊥
    letI : MeasurableSpace (PontryaginDual (Multiplicative Γ)) := borel _
    ∃ μ : Measure (PontryaginDual (Multiplicative Γ)), IsFiniteMeasure μ ∧
      ∀ γ : Γ, ω (u (Multiplicative.ofAdd γ) : A)
        = ∫ χ, ((χ (Multiplicative.ofAdd γ) : Circle) : ℂ) ∂μ
end PI.Bochner


