-- Prove2me | Definitions.hex_9b.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpperCurve
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpperCurve
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:11:36.846517+00:00
-- url     : https://prove2.me/theorems/9b7721e0-0b91-4dd8-98eb-86134dfa0931
-- title:
--   Statements Nef Count Upper Curve
-- statement:
--   Definitions and structural lemmas for Statements Nef Count Upper Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsNefCountUpperCurve.lean

import Mathlib
import Definitions.hex_20.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpper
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
def NefCountUpperCurve.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (A : HermLine ι) (P0 : Ideal (MRing ι)) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) 1 → Birational y →
    P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) A → IsConjInvariantH A →
    NefOnFibres (mCoordIdeal y) A.a → NefOnGeneric (mCoordIdeal y) A →
    HeightsNonneg II (mCoordIdeal y) A →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) n ≤
        (II K ι (mCoordIdeal y) 1 (fun _ => A) + ε) * (n : ℝ)
end
end GroundTheory.Heights₂.Heights.Targets


