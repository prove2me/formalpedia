-- Prove2me | Definitions.hex_15.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallCountBound
-- name    : GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallCountBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:50:42.977926+00:00
-- url     : https://prove2.me/theorems/158f1d57-c4f6-536b-ab04-365e589fea6b
-- title:
--   St FSSmall Count Bound
-- statement:
--   Definitions and structural lemmas for St FSSmall Count Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/StFSSmallCountBound.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
noncomputable section
def FSSmallCountBound.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (II : IntersectionSystem),
    IsIntersectionSystem II → IsArithVar (mCoordIdeal y) (D + 1) → Birational y →
    ∀ C : ℝ, 1 ≤ C → ∃ R : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      smallSectionCount (IsSmallH (mCoordIdeal y) y (fsScaled ι C)) (chartLat y (fsScaled ι C).a) n ≤
        R * (n : ℝ) ^ (D + 1)
end
end GroundTheory.Heights₂.Heights.ForSecondHalf


