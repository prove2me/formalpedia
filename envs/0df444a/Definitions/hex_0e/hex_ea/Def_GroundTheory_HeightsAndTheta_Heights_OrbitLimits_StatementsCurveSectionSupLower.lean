-- Prove2me | Definitions.hex_0e.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveSectionSupLower
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveSectionSupLower
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:36:31.696049+00:00
-- url     : https://prove2.me/theorems/0eea5bad-2541-5192-9039-c5f1085cee54
-- title:
--   Statements Curve Section Sup Lower
-- statement:
--   Definitions and structural lemmas for Statements Curve Section Sup Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsCurveSectionSupLower.lean

import Mathlib
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
def CurveSectionSupLower.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (A : HermLine ι) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) 1 → Birational y → IsSmoothHerm A →
    ∀ (n : ℕ) (s : Ω), s ∈ chartLat y A.a n → s ≠ 0 → ∀ c : ℝ, IsBoundedH (mCoordIdeal y) y A n c s →
      Real.exp (-((n : ℝ) * II K ι (mCoordIdeal y) 1 (fun _ => A) /
        (Module.finrank ℤ (chartLat y A.a n) : ℝ))) ≤ c
namespace CurveSectionSupLower
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
end CurveSectionSupLower
end
end GroundTheory.Heights₂.Heights.Targets


