-- Prove2me | Definitions.hex_80.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSncAdaptedCoordinatesOfMemNhdsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSncAdaptedCoordinatesOfMemNhdsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:53.525692+00:00
-- url     : https://prove2.me/theorems/80832dff-0163-5ed7-ae83-68e3393c1105
-- title:
--   Is Snc Adapted Coordinates Of Mem Nhds Statement
-- statement:
--   Definitions and structural lemmas for Is Snc Adapted Coordinates Of Mem Nhds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSncAdaptedCoordinatesOfMemNhdsStatement.lean

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSncAdaptedCoordinatesOfMemNhds
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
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


