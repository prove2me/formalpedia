-- Prove2me | Definitions.hex_5d.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_LocHeckeInert
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_LocHeckeInert
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:56:31.583744+00:00
-- url     : https://prove2.me/theorems/5d64c2ac-7322-50f3-b217-33e5ab443131
-- title:
--   Loc Hecke Inert
-- statement:
--   Definitions and structural lemmas for Loc Hecke Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/LocHeckeInert.lean

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_f0.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_LocHeckeInert
import Definitions.hex_b3.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DeepHecke
import Definitions.hex_57.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_PolyAlg
import Definitions.hex_90.hex_af.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SphIndep
import Definitions.hex_da.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_BrMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.H


