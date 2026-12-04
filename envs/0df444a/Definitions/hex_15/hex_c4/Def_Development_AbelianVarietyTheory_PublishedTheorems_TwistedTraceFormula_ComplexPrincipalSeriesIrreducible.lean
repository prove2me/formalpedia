-- Prove2me | Definitions.hex_15.hex_c4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ComplexPrincipalSeriesIrreducible
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ComplexPrincipalSeriesIrreducible
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:46:47.692449+00:00
-- url     : https://prove2.me/theorems/15c4b2b8-233d-595c-bb60-d99a06457005
-- title:
--   Complex Principal Series Irreducible
-- statement:
--   Definitions and structural lemmas for Complex Principal Series Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ComplexPrincipalSeriesIrreducible.lean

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
def ComplexPrincipalSeriesIrreducible : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ) (W : Flag n a), IsIsoFlag ε j W → (∀ i, 1 ≤ j i) →
    ∀ (b : ℕ) (W' : Flag n b), IsIsoFlag ε (fun _ => 1) W' → (∀ i, W i ∈ Set.range W') →
    W' (Fin.last b) = W (Fin.last a) →
    ∀ (χ : Matrix (Fin n) (Fin n) ℂ → (ℂ →L[ℂ] ℂ)) (y : Fin b → ℝ), IsURepOn (mats (leviOne ε W' ⊓ slPart ε W)) χ →
      ∀ μ : Measure ↥(KG ε ⊓ slPart ε W), μ.IsHaarMeasure → IsProbabilityMeasure μ →
        ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
          (ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X))
          (ι : indFun (slPart ε W) (fun _ => 1) W' χ (fun l => Complex.I * y l) →ₗ[ℂ] X),
          IsIndModel (slPart ε W) (KG ε ⊓ slPart ε W) μ _ ρ ι ∧ IsIrredOn (mats (slPart ε W)) ρ
end GlobalTheory.Published
end


