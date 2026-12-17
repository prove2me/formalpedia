-- Prove2me | Definitions.hex_0c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncChartSingleEquation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncChartSingleEquation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:16:34.575903+00:00
-- url     : https://prove2.me/theorems/0ca53944-e361-5c62-ba5a-a5d1cd1e7db6
-- title:
--   Snc Chart Single Equation
-- statement:
--   Definitions and structural lemmas for Snc Chart Single Equation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncChartSingleEquation.lean

import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Mathlib
import Definitions.hex_e6.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsSncChartStatement
import Definitions.hex_80.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSncAdaptedCoordinatesOfMemNhdsStatement
import Definitions.hex_22.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointNotInSncBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
set_option autoImplicit false
namespace GlobalTheory.PairStep
end GlobalTheory.PairStep


