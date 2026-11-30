-- Prove2me | Definitions.hex_df.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegFormCompare
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegFormCompare
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:30:31.557135+00:00
-- url     : https://prove2.me/theorems/df2f9973-3213-5c6e-b041-2d8782dbaf6f
-- title:
--   PReg Form Compare
-- statement:
--   Definitions and structural lemmas for PReg Form Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegFormCompare.lean

import Mathlib
import Definitions.hex_6d.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegFormCompare
import Definitions.hex_12.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial Matrix Filter Topology ReciprocityTheory.AnForm ComplexSets
open scoped ContDiff ComplexOrder
noncomputable section
namespace RegularizedFormComparison
open TubeFormComparison
end RegularizedFormComparison
end
end GroundTheory.Heights₂.Heights


