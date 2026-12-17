-- Prove2me | Definitions.hex_2f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTopPowerPullbackSmallerDimEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTopPowerPullbackSmallerDimEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:31:52.82698+00:00
-- url     : https://prove2.me/theorems/2fec3a4c-e09c-515f-81b3-57973f005d0d
-- title:
--   Chern Form Top Power Pullback Smaller Dim Eq Zero
-- statement:
--   Definitions and structural lemmas for Chern Form Top Power Pullback Smaller Dim Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormTopPowerPullbackSmallerDimEqZero.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChartMetricBlockForm
import Definitions.hex_2d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOffClosedSubset
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChernLowDim
open MeasureTheory Set GlobalTheory.ChartGlue GlobalTheory.Points
end GlobalTheory.ChernLowDim


