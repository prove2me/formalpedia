-- Prove2me | Definitions.hex_f4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveIsAffineAndFiniteIntStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveIsAffineAndFiniteIntStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:32:08.145827+00:00
-- url     : https://prove2.me/theorems/f4f9369f-831f-5b83-814e-a7c0dfcad988
-- title:
--   Arithmetic Curve Is Affine And Finite Int Statement
-- statement:
--   Definitions and structural lemmas for Arithmetic Curve Is Affine And Finite Int Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticCurveIsAffineAndFiniteIntStatement.lean

import Mathlib
import Definitions.hex_eb.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveIsAffineAndFiniteInt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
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


