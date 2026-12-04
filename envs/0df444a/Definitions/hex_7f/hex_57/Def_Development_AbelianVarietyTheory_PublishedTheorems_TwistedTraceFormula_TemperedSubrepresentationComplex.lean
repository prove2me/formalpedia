-- Prove2me | Definitions.hex_7f.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentationComplex
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentationComplex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:34:47.435152+00:00
-- url     : https://prove2.me/theorems/7f57cbe2-421a-5d3b-89b8-0d97b8f69f6f
-- title:
--   Tempered Subrepresentation Complex
-- statement:
--   Definitions and structural lemmas for Tempered Subrepresentation Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/TemperedSubrepresentationComplex.lean

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.OpTrace GlobalTheory.LeviFactor
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible IsIrredSubrep)
open scoped InnerProductSpace
namespace GlobalTheory.Published
def TemperedSubrepresentationComplex : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ) (W : Flag n a), IsIsoFlag ε j W → (∀ i, 1 ≤ j i) →
    ∀ (b : ℕ) (W' : Flag n b), IsIsoFlag ε (fun _ => 1) W' → (∀ i, W i ∈ Set.range W') →
    W' (Fin.last b) = W (Fin.last a) →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Nontrivial H → IsURepOn (mats (glPart ε W)) π →
      IsIrredOn (mats (glPart ε W)) π → ∀ ν : Measure (glPart ε W), ν.IsHaarMeasure →
      (∀ v w, IsKFinIn (glPart ε W) π v → IsKFinIn (glPart ε W) π w → ∀ r : ℝ, 0 < r →
        Integrable (fun g : glPart ε W => ‖⟪v, π (uMat g.1) w⟫_ℂ‖ ^ (2 + r)) ν) →
      ∃ (χ : Matrix (Fin n) (Fin n) ℂ → (ℂ →L[ℂ] ℂ)) (y : Fin b → ℝ),
        IsURepOn (mats (leviOne ε W' ⊓ glPart ε W)) χ ∧
        ∀ μ : Measure ↥(KG ε ⊓ glPart ε W), μ.IsHaarMeasure → IsProbabilityMeasure μ →
          ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
            (ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X))
            (ι : indFun (glPart ε W) (fun _ => 1) W' χ (fun l => Complex.I * y l) →ₗ[ℂ] X),
            IsIndModel (glPart ε W) (KG ε ⊓ glPart ε W) μ _ ρ ι ∧
            ∃ T : H →ₗᵢ[ℂ] X, ∀ g ∈ glPart ε W, ∀ v, T (π (uMat g) v) = ρ (uMat g) (T v)
end GlobalTheory.Published
end


