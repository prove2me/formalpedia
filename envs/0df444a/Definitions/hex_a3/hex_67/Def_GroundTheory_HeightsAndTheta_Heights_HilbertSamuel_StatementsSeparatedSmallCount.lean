-- Prove2me | Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:47:28.892948+00:00
-- url     : https://prove2.me/theorems/a367daa9-35f4-5d8f-ae43-94eeeea56d4a
-- title:
--   Statements Separated Small Count
-- statement:
--   Definitions and structural lemmas for Statements Separated Small Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSeparatedSmallCount.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
noncomputable section
def SeparatedSmallCount.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι) (τ : ℕ) (b : ℝ),
    IsArithVar (mCoordIdeal y) (D + 1) → Birational y → 0 ≤ b →
    (∀ s : Ω, s ∈ chartLat y A.a τ → s ≠ 0 → ∀ c : ℝ, c < Real.exp (-b) →
      ¬ IsBoundedH (mCoordIdeal y) y A τ c s) →
    smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) τ ≤
      (Module.finrank ℤ (chartLat y A.a τ) : ℝ) * (b + Real.log 3)
section Inhabitant
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
end Inhabitant
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


