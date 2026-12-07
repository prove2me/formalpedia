-- Prove2me | Definitions.hex_98.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelBoundOfQuotedTheoremsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelBoundOfQuotedTheoremsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T19:36:31.531674+00:00
-- url     : https://prove2.me/theorems/986ed7d8-8228-5155-8b4c-6c4a2cce0fb4
-- title:
--   Arith Hilbert Samuel Bound Of Quoted Theorems Statement
-- statement:
--   Definitions and structural lemmas for Arith Hilbert Samuel Bound Of Quoted Theorems Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelBoundOfQuotedTheoremsStatement.lean

import Mathlib
import Definitions.hex_15.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHilbertSamuelBound
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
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


