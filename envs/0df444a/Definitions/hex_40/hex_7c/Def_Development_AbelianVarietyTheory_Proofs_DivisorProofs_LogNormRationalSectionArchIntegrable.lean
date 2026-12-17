-- Prove2me | Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormRationalSectionArchIntegrable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormRationalSectionArchIntegrable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:52:36.767337+00:00
-- url     : https://prove2.me/theorems/407c89a5-777e-52ae-90b5-1ce59777d400
-- title:
--   Log Norm Rational Section Arch Integrable
-- statement:
--   Definitions and structural lemmas for Log Norm Rational Section Arch Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormRationalSectionArchIntegrable.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_ae.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithVarComplexPointsCompactStatement
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchIntegrableRegularVariety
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
open Set Filter Topology
namespace GlobalTheory.LogNormIntGen
end GlobalTheory.LogNormIntGen


