-- Prove2me | Definitions.hex_72.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallFinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:49:26.486765+00:00
-- url     : https://prove2.me/theorems/72f59e57-0ac1-47c3-9593-1c4e9cc44f34
-- title:
--   St FSSmall Finite
-- statement:
--   Definitions and structural lemmas for St FSSmall Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/StFSSmallFinite.lean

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
def FSSmallFinite.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ), IsArithVar (mCoordIdeal y) (D + 1) → Birational y →
    ∀ (C : ℝ) (n : ℕ), {σ : chartLat y (fsScaled ι C).a n |
      IsSmallH (mCoordIdeal y) y (fsScaled ι C) n (σ : Ω)}.Finite
end
end GroundTheory.Heights₂.Heights.ForSecondHalf


