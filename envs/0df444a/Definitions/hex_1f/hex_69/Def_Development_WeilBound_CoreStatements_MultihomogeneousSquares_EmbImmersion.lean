-- Prove2me | Definitions.hex_1f.hex_69.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_EmbImmersion
-- name    : Development_WeilBound_CoreStatements_MultihomogeneousSquares_EmbImmersion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:58:09.962647+00:00
-- url     : https://prove2.me/theorems/1f6979ec-66e4-5bd0-8fe1-362a1f0a4a9b
-- title:
--   Emb Immersion
-- statement:
--   Definitions and structural lemmas for Emb Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/EmbImmersion.lean

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_08.hex_f8.Def_Development_WeilBound_CoreStatements_CentralCharts_PotLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SquareStatements
open MvPolynomial Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)
end SquareStatements


