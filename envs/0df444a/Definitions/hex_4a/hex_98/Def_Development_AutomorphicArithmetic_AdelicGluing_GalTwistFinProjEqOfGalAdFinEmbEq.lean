-- Prove2me | Definitions.hex_4a.hex_98.Def_Development_AutomorphicArithmetic_AdelicGluing_GalTwistFinProjEqOfGalAdFinEmbEq
-- name    : Development_AutomorphicArithmetic_AdelicGluing_GalTwistFinProjEqOfGalAdFinEmbEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:48:07.178864+00:00
-- url     : https://prove2.me/theorems/4a980167-9105-5758-be7d-bb80e4c9e820
-- title:
--   Gal Twist Fin Proj Eq Of Gal Ad Fin Emb Eq
-- statement:
--   Definitions and structural lemmas for Gal Twist Fin Proj Eq Of Gal Ad Fin Emb Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/GalTwistFinProjEqOfGalAdFinEmbEq.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_13.hex_37.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalAdEq
import Definitions.hex_1c.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdNormOne
import Definitions.hex_9b.hex_52.Def_Development_AutomorphicArithmetic_AdelicQuotients_CentralSectionBaseChange
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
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


