-- Prove2me | Definitions.hex_99.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AbsTaylor
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AbsTaylor
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:50:22.054491+00:00
-- url     : https://prove2.me/theorems/99c727e3-9743-558a-ba45-df1cb677aaa6
-- title:
--   Abs Taylor
-- statement:
--   Definitions and structural lemmas for Abs Taylor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/AbsTaylor.lean

import Mathlib
import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_15.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Reduce
import Definitions.hex_74.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Taylor
import Definitions.hex_93.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AbsGrow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Fx UpperTheory.ConvolutionTheory.BW


