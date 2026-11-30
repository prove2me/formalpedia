-- Prove2me | Definitions.hex_1f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusWeightDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusWeightDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T15:56:44.393448+00:00
-- url     : https://prove2.me/theorems/1ffa4f9c-ad44-58d2-9194-d8ad04a4e83c
-- title:
--   Torus Weight Decomposition
-- statement:
--   Definitions and structural lemmas for Torus Weight Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusWeightDecomposition.lean

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_59.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OneParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.CompanionTheory.RgDsTor
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW PositivityTheory.RgDs.K
variable {n : ℕ}
end GlobalTheory.CompanionTheory.RgDsTor


