-- Prove2me | Definitions.hex_74.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Taylor
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Taylor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:09:48.299559+00:00
-- url     : https://prove2.me/theorems/74d3be18-dd85-5e9e-867b-2ec55b3c8aec
-- title:
--   Taylor
-- statement:
--   Definitions and structural lemmas for Taylor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/Taylor.lean

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_a9.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumTaylorOfExpBounds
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


