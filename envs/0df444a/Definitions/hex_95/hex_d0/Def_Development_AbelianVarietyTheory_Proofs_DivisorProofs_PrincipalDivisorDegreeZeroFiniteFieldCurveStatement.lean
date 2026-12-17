-- Prove2me | Definitions.hex_95.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalDivisorDegreeZeroFiniteFieldCurveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalDivisorDegreeZeroFiniteFieldCurveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:30:43.481484+00:00
-- url     : https://prove2.me/theorems/95d09ea9-89cb-56ba-8b8b-7d0cb2371e05
-- title:
--   Principal Divisor Degree Zero Finite Field Curve Statement
-- statement:
--   Definitions and structural lemmas for Principal Divisor Degree Zero Finite Field Curve Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalDivisorDegreeZeroFiniteFieldCurveStatement.lean

import Mathlib
import Definitions.hex_8b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalDivisorDegreeZeroFiniteFieldCurve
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


