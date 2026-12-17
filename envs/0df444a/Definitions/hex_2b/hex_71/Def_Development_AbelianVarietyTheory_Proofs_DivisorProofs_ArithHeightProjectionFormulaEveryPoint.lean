-- Prove2me | Definitions.hex_2b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightProjectionFormulaEveryPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightProjectionFormulaEveryPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:30:51.852856+00:00
-- url     : https://prove2.me/theorems/2b710fd8-f425-5f57-8809-8935e5d36a7c
-- title:
--   Arith Height Projection Formula Every Point
-- statement:
--   Definitions and structural lemmas for Arith Height Projection Formula Every Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHeightProjectionFormulaEveryPoint.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_72.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightPullbackResidueDegreeStatement
import Definitions.hex_56.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightProjectionFormulaPointCurveStatement
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightProjectionFormulaInductiveStepStatement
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
namespace GlobalTheory.MixHt
end GlobalTheory.MixHt


