-- Prove2me | Definitions.hex_fb.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:02.094331+00:00
-- url     : https://prove2.me/theorems/fbc66447-52fa-53e5-87ca-5566251e960a
-- title:
--   PFSSmall Finite
-- statement:
--   Definitions and structural lemmas for PFSSmall Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PFSSmallFinite.lean

import Mathlib
import Definitions.hex_72.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallFinite
import Definitions.hex_99.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StSmallFormsFinite
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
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
namespace FSSmallFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end FSSmallFinite
end
end GroundTheory.Heights₂.Heights.ForSecondHalf


