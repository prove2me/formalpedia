-- Prove2me | Definitions.hex_03.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionSupBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionSupBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:34:50.142052+00:00
-- url     : https://prove2.me/theorems/03400a34-4d0d-41b5-a525-e9b21d14d898
-- title:
--   PSection Sup Bound
-- statement:
--   Definitions and structural lemmas for PSection Sup Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionSupBound.lean

import Mathlib
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace SectionSupBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def chartPiece (c : ∀ k, ι k) : Set ((Σ k, ι k) → ℂ) :=
  Metric.closedBall 0 1 ∩ {w | ∀ k, w ⟨k, c k⟩ = 1}
end SectionSupBound
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


