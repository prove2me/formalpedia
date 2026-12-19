-- Prove2me | Definitions.hex_17.hex_72.Def_Development_AutomorphicArithmetic_AdelicGluing_ExistsGaloisTransportLocalGLPreservingIwahori
-- name    : Development_AutomorphicArithmetic_AdelicGluing_ExistsGaloisTransportLocalGLPreservingIwahori
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:48:23.194202+00:00
-- url     : https://prove2.me/theorems/1772ff8e-45e1-5ace-a6fa-d9a9719f0841
-- title:
--   Exists Galois Transport Local GLPreserving Iwahori
-- statement:
--   Definitions and structural lemmas for Exists Galois Transport Local GLPreserving Iwahori, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/ExistsGaloisTransportLocalGLPreservingIwahori.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_27.hex_ee.Def_Development_AutomorphicArithmetic_AdelicQuotients_FinAtMapGLGalAdMemIwahori
import Definitions.hex_13.hex_37.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalAdEq
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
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
open GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing TensorProduct ValuativeRel
variable {E : Type} [Field E] [NumberField E]
end SlopeTestRemainingChoices


