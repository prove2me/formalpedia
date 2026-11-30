-- Prove2me | Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:58:16.403968+00:00
-- url     : https://prove2.me/theorems/c2b4e064-1164-5d2f-a1e5-c3b3c69e10ab
-- title:
--   Statements Embedding Weight
-- statement:
--   Definitions and structural lemmas for Statements Embedding Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsEmbeddingWeight.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
def EmbeddingWeight.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (F : Type) [Field F] [NumberField F] [Algebra F Ω]
    (y : (Σ k, ι k) → Ω) (Λ : (F →+* ℂ) → ℝ),
    (∀ sg, 0 < Λ sg) → (∀ sg, Λ (NumberField.ComplexEmbedding.conjugate sg) = Λ sg) →
    (∀ z ∈ mcPts (mCoordIdeal y), ∃! sg : F →+* ℂ, LiesOver y sg z) →
    ∃ B : HermLine ι, B.a = 0 ∧ IsSmoothHerm B ∧ IsConjInvariantH B ∧
      ∀ z ∈ mcPts (mCoordIdeal y), ∀ sg : F →+* ℂ, LiesOver y sg z → B.h =ᶠ[𝓝 z] fun _ => Λ sg
section Inhabitants
open ProjLine
def trivialWeight (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] : HermLine ι :=
  HermLine.ofWeight (fun _ => 0) (fun _ _ _ => rfl)
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


