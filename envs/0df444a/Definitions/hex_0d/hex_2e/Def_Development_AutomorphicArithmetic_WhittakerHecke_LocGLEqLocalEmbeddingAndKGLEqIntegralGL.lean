-- Prove2me | Definitions.hex_0d.hex_2e.Def_Development_AutomorphicArithmetic_WhittakerHecke_LocGLEqLocalEmbeddingAndKGLEqIntegralGL
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_LocGLEqLocalEmbeddingAndKGLEqIntegralGL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:51:48.750679+00:00
-- url     : https://prove2.me/theorems/0d2e0091-5096-5b7b-80a5-ff99eca3ab14
-- title:
--   Loc GLEq Local Embedding And KGLEq Integral GL
-- statement:
--   Definitions and structural lemmas for Loc GLEq Local Embedding And KGLEq Integral GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LocGLEqLocalEmbeddingAndKGLEqIntegralGL.lean

import Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C


