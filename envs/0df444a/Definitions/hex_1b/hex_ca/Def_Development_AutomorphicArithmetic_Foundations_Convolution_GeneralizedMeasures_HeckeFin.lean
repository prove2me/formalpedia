-- Prove2me | Definitions.hex_1b.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFin
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:54:34.362658+00:00
-- url     : https://prove2.me/theorems/1bca811b-ff04-5e8a-8215-54eba35e8807
-- title:
--   Hecke Fin
-- statement:
--   Definitions and structural lemmas for Hecke Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/HeckeFin.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_03.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_StepFin
import Definitions.hex_41.hex_24.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_SphAct
import Definitions.hex_54.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_PolyMem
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
section SlopeTestRemainingChoices
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end SlopeTestRemainingChoices


