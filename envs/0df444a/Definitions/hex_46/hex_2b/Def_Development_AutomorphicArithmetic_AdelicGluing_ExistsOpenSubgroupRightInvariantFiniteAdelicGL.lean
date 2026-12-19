-- Prove2me | Definitions.hex_46.hex_2b.Def_Development_AutomorphicArithmetic_AdelicGluing_ExistsOpenSubgroupRightInvariantFiniteAdelicGL
-- name    : Development_AutomorphicArithmetic_AdelicGluing_ExistsOpenSubgroupRightInvariantFiniteAdelicGL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:48:32.046577+00:00
-- url     : https://prove2.me/theorems/462b7b0d-681e-5b56-adb5-bdb0f70423ff
-- title:
--   Exists Open Subgroup Right Invariant Finite Adelic GL
-- statement:
--   Definitions and structural lemmas for Exists Open Subgroup Right Invariant Finite Adelic GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/ExistsOpenSubgroupRightInvariantFiniteAdelicGL.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open scoped ComplexConjugate


