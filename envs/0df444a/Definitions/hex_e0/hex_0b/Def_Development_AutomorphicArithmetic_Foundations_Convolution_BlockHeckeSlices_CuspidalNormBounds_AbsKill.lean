-- Prove2me | Definitions.hex_e0.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_AbsKill
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_AbsKill
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:54:29.155663+00:00
-- url     : https://prove2.me/theorems/e00bb931-99e3-57d4-acbb-1a418e409de3
-- title:
--   Abs Kill
-- statement:
--   Definitions and structural lemmas for Abs Kill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/AbsKill.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_99.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AbsTaylor
import Definitions.hex_9d.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_LiftSingle
import Definitions.hex_f1.hex_66.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_SubEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial PositivityTheory.Rg.Fx


