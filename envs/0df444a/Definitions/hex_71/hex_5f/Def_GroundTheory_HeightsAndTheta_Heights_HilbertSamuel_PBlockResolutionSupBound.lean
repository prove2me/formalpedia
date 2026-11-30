-- Prove2me | Definitions.hex_71.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionSupBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionSupBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:41.871535+00:00
-- url     : https://prove2.me/theorems/715fa4e4-36f3-5dda-b193-984ed342d350
-- title:
--   PBlock Resolution Sup Bound
-- statement:
--   Definitions and structural lemmas for PBlock Resolution Sup Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionSupBound.lean

import Mathlib
import Definitions.hex_bd.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionImageSup
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology
noncomputable section
namespace BlockResolutionSupBound
section Invariance
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Invariance
end BlockResolutionSupBound
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


