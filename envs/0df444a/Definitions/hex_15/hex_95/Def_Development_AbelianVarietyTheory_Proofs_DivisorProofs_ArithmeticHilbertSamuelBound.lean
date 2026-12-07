-- Prove2me | Definitions.hex_15.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHilbertSamuelBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHilbertSamuelBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T19:33:35.990686+00:00
-- url     : https://prove2.me/theorems/1595ea49-d112-5316-8bdd-9af009c2725b
-- title:
--   Arithmetic Hilbert Samuel Bound
-- statement:
--   Definitions and structural lemmas for Arithmetic Hilbert Samuel Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticHilbertSamuelBound.lean

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_29.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExplicitArithmeticHilbertSamuelBoundStatement
import Definitions.hex_85.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniNumberFieldOfHilbertSamuelQuotedStatement
import Definitions.hex_d4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeLowerBoundTopLatticeOffHypersurfaceStatement
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormHeightEqHt
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRightInvOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
namespace GlobalTheory.HSShort
end GlobalTheory.HSShort


