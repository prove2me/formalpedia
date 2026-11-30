-- Prove2me | Definitions.hex_eb.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphPoints
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:29.920163+00:00
-- url     : https://prove2.me/theorems/ebe467b8-f053-58c2-a307-9ec742d2830a
-- title:
--   Statements Lift Graph Points
-- statement:
--   Definitions and structural lemmas for Statements Lift Graph Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsLiftGraphPoints.lean

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
def LiftGraphPoints.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (n : K → ℤ) (r : ℕ) (v : Fin r → Ω),
    (∀ j, v j ∈ chartLat y n 1) → KH.GeneratesOn y n v →
    ∀ w ∈ mcPts (mCoordIdeal y), ∃ z ∈ mcPts (mCoordIdeal (addBlock y v)), basePart₂ z = w
end
end GroundTheory.Heights₂.Heights.Targets


