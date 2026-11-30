-- Prove2me | Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:04:36.588602+00:00
-- url     : https://prove2.me/theorems/d2501ca5-40a3-48e7-a871-9f2642501453
-- title:
--   Discrete Series Classification Iff
-- statement:
--   Definitions and structural lemmas for Discrete Series Classification Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesClassificationIff.lean

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.Published
def DiscreteSeriesClassification : Prop :=
  ∀ n : ℕ, ∃ (H : (Fin n → Bool) → (Fin n → ℝ) → Type) (_ : ∀ ε lam, NormedAddCommGroup (H ε lam))
    (_ : ∀ ε lam, InnerProductSpace ℂ (H ε lam))
    (π : ∀ ε lam, Matrix (Fin n) (Fin n) ℂ → (H ε lam →L[ℂ] H ε lam)),
    (∀ (ε : Fin n → Bool) (lam : Fin n → ℝ),
      (StrictAnti lam ∧ ∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ)) →

      (CompleteSpace (H ε lam) ∧ Nontrivial (H ε lam) ∧ IsURepOn (UJset ε) (π ε lam) ∧
          IsIrredOn (UJset ε) (π ε lam) ∧ IsSqIntOn ε (π ε lam)) ∧

        HasInfChar ε (fun a => (lam a : ℂ)) (π ε lam) ∧

        (∃! S : Submodule ℂ (H ε lam), IsKTypeOf ε (π ε lam) (lam + rhoN ε - rhoC ε) S) ∧

        ∀ (μ : Fin n → ℝ) (S : Submodule ℂ (H ε lam)), IsKTypeOf ε (π ε lam) μ S →
          ∃ c : Fin n → Fin n → ℕ, (∀ a b, c a b ≠ 0 → a < b) ∧
            μ = (lam + rhoN ε - rhoC ε) + ∑ a, ∑ b, (c a b : ℝ) • root a b) ∧

    ∀ (ε : Fin n → Bool) (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      (σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')),
      (CompleteSpace H' ∧ Nontrivial H' ∧ IsURepOn (UJset ε) σ ∧ IsIrredOn (UJset ε) σ ∧ IsSqIntOn ε σ) →
      ∃ (s : Equiv.Perm (Fin n)) (mu : Fin n → ℝ),
        (StrictAnti mu ∧ ∀ a, ∃ m : ℤ, mu a - ((n : ℝ) - 1) / 2 = (m : ℝ)) ∧
        (∀ a b, a < b → ε (s a) = ε (s b) → s a < s b) ∧
        ∃ T : H' ≃ₗᵢ[ℂ] H (ε ∘ s) mu, ∀ g ∈ UJset (ε ∘ s), ∀ v,
          T (σ (g.submatrix s.symm s.symm) v) = π (ε ∘ s) mu g (T v)
end GlobalTheory.Published


