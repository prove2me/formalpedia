-- Prove2me | Definitions.hex_59.hex_62.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_CharpolyFactorCoeffZeroValuationEqProd
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_CharpolyFactorCoeffZeroValuationEqProd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:20:26.566652+00:00
-- url     : https://prove2.me/theorems/59620904-91ee-5fb9-bd96-9b4e20c303c6
-- title:
--   Charpoly Factor Coeff Zero Valuation Eq Prod
-- statement:
--   Definitions and structural lemmas for Charpoly Factor Coeff Zero Valuation Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/CharpolyFactorCoeffZeroValuationEqProd.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open Polynomial
namespace UpperTheory.ConvolutionTheory.G.TA1
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {n : ℕ}
end UpperTheory.ConvolutionTheory.G.TA1


