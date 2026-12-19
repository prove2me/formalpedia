-- Prove2me | Definitions.hex_2e.hex_8f.Def_Development_AutomorphicArithmetic_AdelicGluing_BaseChangeLevelIsOpenIsCompactContainsIwahori
-- name    : Development_AutomorphicArithmetic_AdelicGluing_BaseChangeLevelIsOpenIsCompactContainsIwahori
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:48:30.580919+00:00
-- url     : https://prove2.me/theorems/2e8f6e82-c21c-567c-a592-1cb40a44ed95
-- title:
--   Base Change Level Is Open Is Compact Contains Iwahori
-- statement:
--   Definitions and structural lemmas for Base Change Level Is Open Is Compact Contains Iwahori, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/BaseChangeLevelIsOpenIsCompactContainsIwahori.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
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
section SlopeTestRemainingChoices
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end SlopeTestRemainingChoices


