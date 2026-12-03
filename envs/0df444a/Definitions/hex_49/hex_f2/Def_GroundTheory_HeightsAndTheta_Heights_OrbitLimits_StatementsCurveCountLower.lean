-- Prove2me | Definitions.hex_49.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveCountLower
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveCountLower
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T23:46:01.775293+00:00
-- url     : https://prove2.me/theorems/49f265e1-39b2-509e-bbb6-99508c4fa06e
-- title:
--   Statements Curve Count Lower
-- statement:
--   Definitions and structural lemmas for Statements Curve Count Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsCurveCountLower.lean

import Mathlib
import Definitions.hex_da.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMoriwakiBigCurve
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
open ReciprocityTheory.ChartRestriction.G.Geo
def CurveCountLower.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) 1 → Birational y → IsSmoothHerm A →
    IsConjInvariantH A →
    ∃ C : ℝ, ∀ τ : ℕ, 1 ≤ τ →
      (τ : ℝ) * II K ι (mCoordIdeal y) 1 (fun _ => A) - C ≤
        smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) τ
namespace CurveCountLower
end CurveCountLower
end GroundTheory.Heights₂.Heights.Targets


