-- Prove2me | Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoordinateStratumEtaleChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoordinateStratumEtaleChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:23:34.56163+00:00
-- url     : https://prove2.me/theorems/8b828a0e-929a-5117-a65c-637306b189aa
-- title:
--   Smooth Coordinate Stratum Etale Chart
-- statement:
--   Definitions and structural lemmas for Smooth Coordinate Stratum Etale Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothCoordinateStratumEtaleChart.lean

import Mathlib
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackProportionalOfProporti
import Definitions.hex_47.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCoordinatesOnOpenOfIsTopFormFrameStatement
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularMapCAppendMapLinForm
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
open GlobalTheory.LogPair TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PairStep
end GlobalTheory.PairStep


