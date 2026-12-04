-- Prove2me | Definitions.hex_b3.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DeepHecke
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DeepHecke
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:32:20.949279+00:00
-- url     : https://prove2.me/theorems/b37ed3b6-d5f0-50e4-8b1d-3c9c12543927
-- title:
--   Deep Hecke
-- statement:
--   Definitions and structural lemmas for Deep Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/DeepHecke.lean

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DeepAbs
import Definitions.hex_e6.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThMatch
import Definitions.hex_c6.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SigInv
import Definitions.hex_ca.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DefBridge
import Definitions.hex_d7.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_UnrQ
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
import Definitions.hex_fe.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubiniHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H


