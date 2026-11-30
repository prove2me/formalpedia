-- Prove2me | Definitions.hex_9c.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_SepNodeQuad
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_SepNodeQuad
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:27:34.116957+00:00
-- url     : https://prove2.me/theorems/9cea3202-bb4a-4932-8517-4b0e506882a3
-- title:
--   Sep Node Quad
-- statement:
--   Definitions and structural lemmas for Sep Node Quad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/SepNodeQuad.lean

import Mathlib
import Definitions.hex_5d.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_TwoNode
import Definitions.hex_48.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology
noncomputable def UpperTheory.ConvolutionTheory.FX.sepNode (y : ℝ) (b : Bool) : ℝ :=
  if b then y + Real.sqrt (y ^ 2 - 1) else y - Real.sqrt (y ^ 2 - 1)


