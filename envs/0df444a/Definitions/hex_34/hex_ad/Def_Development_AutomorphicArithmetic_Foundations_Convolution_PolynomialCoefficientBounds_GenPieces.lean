-- Prove2me | Definitions.hex_34.hex_ad.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_GenPieces
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_GenPieces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:22:29.573695+00:00
-- url     : https://prove2.me/theorems/34adede3-062b-563d-8bcc-11b4c8958abc
-- title:
--   Gen Pieces
-- statement:
--   Definitions and structural lemmas for Gen Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/GenPieces.lean

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_6e.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_CoeffL1NormNonneg
import Definitions.hex_37.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PieceHom
import Definitions.hex_16.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_IntMvPolynomialCoeffAbsSumAddLe
import Definitions.hex_3f.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AevalSingleZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx


