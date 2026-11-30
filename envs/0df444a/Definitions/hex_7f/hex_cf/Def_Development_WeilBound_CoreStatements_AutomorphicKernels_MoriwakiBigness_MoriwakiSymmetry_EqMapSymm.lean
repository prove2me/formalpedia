-- Prove2me | Definitions.hex_7f.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiSymmetry_EqMapSymm
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiSymmetry_EqMapSymm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:48:21.349449+00:00
-- url     : https://prove2.me/theorems/7fcf2727-57c2-580e-9d65-48205d46491b
-- title:
--   Eq Map Symm
-- statement:
--   Definitions and structural lemmas for Eq Map Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/MoriwakiSymmetry/EqMapSymm.lean

import Mathlib
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace PositivityTheory.MbAis.DenseCurves
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo CoverDenseAlt.Rename₂ CoverDenseAlt.HtF
open GroundTheory.Heights₂.Heights (blockIdx Cone BlockNonzero orbitIdeal ArithVariety chartMonomial)
end PositivityTheory.MbAis.DenseCurves
end


