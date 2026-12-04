-- Prove2me | Definitions.hex_e2.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtInt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtInt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:53:01.203168+00:00
-- url     : https://prove2.me/theorems/e269d51c-54f3-5e04-a63c-6cff394cb311
-- title:
--   Has FDeriv At Int
-- statement:
--   Definitions and structural lemmas for Has FDeriv At Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasFDerivAtInt.lean

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_f7.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointInChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LevelPointCoordinates
section fam
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
def UX (X : Type) [TopologicalSpace X] : Set (X × ℂ) := Set.univ ×ˢ {τ : ℂ | τ ≠ 0}
def Good (Φ : X → V1 E) : Prop :=
  ContDiffOn ℝ ∞ (fun q : X × ℂ => (Φ q.1 : ℂ → E) q.2) (UX X) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ {τ | τ ≠ 0} →
      ∃ C : Set X, IsCompact C ∧ ∀ v, v ∉ C → ∀ τ ∈ K, (Φ v : ℂ → E) τ = 0
def IsInt (μ : Measure X) (ℓ : X → E →L[ℂ] E) (Φ : X → V1 E) (f : V1 E) : Prop :=
  ∀ τ : ℂ, τ ≠ 0 → (f : ℂ → E) τ = ∫ v, ℓ v ((Φ v : ℂ → E) τ) ∂μ
section int
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (ℓ : X → E →L[ℂ] E)
end int
end fam
end Formalism.FourierDecayAlt.P.SliceIntegralLemmas


