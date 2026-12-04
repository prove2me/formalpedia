-- Prove2me | Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:15:15.212787+00:00
-- url     : https://prove2.me/theorems/e1c18d59-edee-594c-91ab-1ac0d6255a06
-- title:
--   Pseudo Coefficient Existence
-- statement:
--   Definitions and structural lemmas for Pseudo Coefficient Existence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PseudoCoefficientExistence.lean

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace GlobalTheory.Published
def IsTemperedKFin {n : ℕ} (ε : Fin n → Bool) (μ : Measure (UJ ε)) {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (π : UJ ε →* (U →L[ℂ] U)) : Prop :=
  ∀ S : Submodule ℂ U, FiniteDimensional ℂ S → (∀ k ∈ KG ε, ∀ u ∈ S, π k u ∈ S) →
    ∀ v ∈ S, ∀ w ∈ S, ∀ e : ℝ, 0 < e → Integrable (fun g => ‖⟪w, π g v⟫_ℂ‖ ^ (2 + e)) μ
def HasPseudoTraces {n : ℕ} (ε : Fin n → Bool) (μ : Measure (UJ ε)) {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (D : UJ ε →* (X →L[ℂ] X)) (f : UJ ε → ℂ) : Prop :=
  HasTrace (repOp D μ f) 1 ∧
    ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] (π : UJ ε →* (U →L[ℂ] U)),
      IsUnitaryRep π → IsTopIrreducible π → IsTemperedKFin ε μ π → ¬ IsUnitEquiv π D → HasTrace (repOp π μ f) 0
def PseudoCoefficientExistence : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (σ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)) (h : IsSqIntIrr ε σ) (μ : Measure (UJ ε)) [μ.IsHaarMeasure],
    ∃ f ∈ CcMat (ujMat ε), IsBiFinite (KG ε) f ∧ HasPseudoTraces ε μ (ujRep h.2.2.1) f
end GlobalTheory.Published
end


