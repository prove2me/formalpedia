-- Prove2me | Definitions.hex_25.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DeepAbs
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DeepAbs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:28.368794+00:00
-- url     : https://prove2.me/theorems/25bf5067-d151-5b16-86e2-15ca92a064d8
-- title:
--   Deep Abs
-- statement:
--   Definitions and structural lemmas for Deep Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/DeepAbs.lean

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_5b.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_CvSmulRight
import Definitions.hex_9b.hex_1f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_NonVan
import Definitions.hex_85.hex_96.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_MemSuppMono
import Definitions.hex_08.hex_21.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymAlg
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H


