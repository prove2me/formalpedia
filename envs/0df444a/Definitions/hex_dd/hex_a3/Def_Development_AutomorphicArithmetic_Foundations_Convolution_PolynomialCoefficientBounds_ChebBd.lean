-- Prove2me | Definitions.hex_dd.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebBd
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebBd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:10:11.190963+00:00
-- url     : https://prove2.me/theorems/dda35b59-07d7-5304-ad9c-0e87fcac3c42
-- title:
--   Cheb Bd
-- statement:
--   Definitions and structural lemmas for Cheb Bd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/ChebBd.lean

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_a9.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumTaylorOfExpBounds
import Definitions.hex_48.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx
open scoped ContDiff


