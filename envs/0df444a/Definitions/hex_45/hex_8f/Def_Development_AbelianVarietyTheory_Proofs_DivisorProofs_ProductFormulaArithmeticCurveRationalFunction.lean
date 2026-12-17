-- Prove2me | Definitions.hex_45.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaArithmeticCurveRationalFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaArithmeticCurveRationalFunction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:39:24.567699+00:00
-- url     : https://prove2.me/theorems/458f972d-05fa-547e-9180-78571584836d
-- title:
--   Product Formula Arithmetic Curve Rational Function
-- statement:
--   Definitions and structural lemmas for Product Formula Arithmetic Curve Rational Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaArithmeticCurveRationalFunction.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardEqFinsumLengthLocalizedMaximalStatement
import Definitions.hex_c1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardQuotSpanEqFinsumLogNormEmbeddingsStatement
import Definitions.hex_f4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveIsAffineAndFiniteIntStatement
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_22.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartSingleton
import Definitions.hex_54.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineArithmeticCurveFinsumOrdLogEqLocalLengthsStatement
import Definitions.hex_05.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineArithmeticCurveSumComplexPointsLogEqRingHoStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CurveProd
end GlobalTheory.CurveProd


