-- Prove2me | Definitions.hex_cb.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineHeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineHeight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:13:11.784596+00:00
-- url     : https://prove2.me/theorems/cb795414-d10e-5705-b128-86181079e74d
-- title:
--   Flag Bundle Hermitian Line Height
-- statement:
--   Definitions and structural lemmas for Flag Bundle Hermitian Line Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleHermitianLineHeight.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_1d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2DbarChartMeasureTransfer
import Definitions.hex_1b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoFlagRationalSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LineNull
open GlobalTheory.CurveDens
end GlobalTheory.LineNull


