-- Prove2me | Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanPairIsPrimeHeightTwoOfCotangentIndependent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanPairIsPrimeHeightTwoOfCotangentIndependent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:19:47.804131+00:00
-- url     : https://prove2.me/theorems/77a47e7d-dcac-54ef-ab6c-b3ae706b29dd
-- title:
--   Span Pair Is Prime Height Two Of Cotangent Independent
-- statement:
--   Definitions and structural lemmas for Span Pair Is Prime Height Two Of Cotangent Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanPairIsPrimeHeightTwoOfCotangentIndependent.lean

import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_fc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientSpanRange
import Definitions.hex_30.hex_2c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RegDom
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
namespace GlobalTheory.PointSep
open IsLocalRing
end GlobalTheory.PointSep


