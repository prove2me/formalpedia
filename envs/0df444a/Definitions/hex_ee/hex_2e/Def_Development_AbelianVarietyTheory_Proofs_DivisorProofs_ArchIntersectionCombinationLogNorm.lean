-- Prove2me | Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntersectionCombinationLogNorm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntersectionCombinationLogNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:08:31.021481+00:00
-- url     : https://prove2.me/theorems/ee2e54e6-9254-59a4-88de-1449f1f6aa6d
-- title:
--   Arch Intersection Combination Log Norm
-- statement:
--   Definitions and structural lemmas for Arch Intersection Combination Log Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchIntersectionCombinationLogNorm.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_ae.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithVarComplexPointsCompactStatement
import Definitions.hex_5b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartCombinationPowerStatement
import Definitions.hex_7b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralChernCombinationStatement
import Definitions.hex_d6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntegrableRegularVarietyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
namespace GlobalTheory.ChernPoly
end GlobalTheory.ChernPoly


