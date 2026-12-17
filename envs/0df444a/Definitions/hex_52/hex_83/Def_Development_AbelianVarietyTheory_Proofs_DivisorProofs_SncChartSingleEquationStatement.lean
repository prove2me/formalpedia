-- Prove2me | Definitions.hex_52.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncChartSingleEquationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncChartSingleEquationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:52:03.908205+00:00
-- url     : https://prove2.me/theorems/528307bf-ab30-5914-b66c-b14f9cf7dca1
-- title:
--   Snc Chart Single Equation Statement
-- statement:
--   Definitions and structural lemmas for Snc Chart Single Equation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncChartSingleEquationStatement.lean

import Mathlib
import Definitions.hex_0c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncChartSingleEquation
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_80.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSncAdaptedCoordinatesOfMemNhdsStatement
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


