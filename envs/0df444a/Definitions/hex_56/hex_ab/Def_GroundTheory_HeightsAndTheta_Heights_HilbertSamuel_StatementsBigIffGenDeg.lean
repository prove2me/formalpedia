-- Prove2me | Definitions.hex_56.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBigIffGenDeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBigIffGenDeg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T15:55:22.077589+00:00
-- url     : https://prove2.me/theorems/56ab4ef0-e46a-5055-92c8-9b8920921ef0
-- title:
--   Statements Big Iff Gen Deg
-- statement:
--   Definitions and structural lemmas for Statements Big Iff Gen Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBigIffGenDeg.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_9b.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoordinateSecondPoint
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
def BigIffGenDeg.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (M : HermLine ι) (P₀ : Ideal (MRing ι)),
    1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) → P₀ ≤ mCoordIdeal y →
    IsSemipositiveRel P₀ (mCoordIdeal y) M →
    (IndefiniteRowSideFullHecke.HilbertSamuel.IsBig y M.a D ↔ 0 < genDeg (mCoordIdeal y) D M.a)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


