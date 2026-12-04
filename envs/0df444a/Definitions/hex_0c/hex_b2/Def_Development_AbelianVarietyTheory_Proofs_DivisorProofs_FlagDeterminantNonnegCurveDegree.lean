-- Prove2me | Definitions.hex_0c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNonnegCurveDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNonnegCurveDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:33.878533+00:00
-- url     : https://prove2.me/theorems/0cb28558-ae2f-555e-b2f4-f20f5ec13f97
-- title:
--   Flag Determinant Nonneg Curve Degree
-- statement:
--   Definitions and structural lemmas for Flag Determinant Nonneg Curve Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDeterminantNonnegCurveDegree.lean

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.Cartier
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
namespace GlobalTheory.FlagZ
end GlobalTheory.FlagZ


