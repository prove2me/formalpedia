-- Prove2me | Definitions.hex_09.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurveSmallCountLower
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurveSmallCountLower
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:48:08.970318+00:00
-- url     : https://prove2.me/theorems/09d0f290-cb75-4563-a706-409f6e5508c9
-- title:
--   Statements Curve Small Count Lower
-- statement:
--   Definitions and structural lemmas for Statements Curve Small Count Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsCurveSmallCountLower.lean

import Mathlib
import Definitions.hex_0a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsFurther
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
def CurveSmallCountLower.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (A : HermLine ι) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) 1 → Birational y →
    IsSmoothHerm A → IsConjInvariantH A →
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * II K ι (mCoordIdeal y) 1 (fun _ => A) - C ≤
        smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) n
namespace CurveSmallCountLower
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
end CurveSmallCountLower
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


