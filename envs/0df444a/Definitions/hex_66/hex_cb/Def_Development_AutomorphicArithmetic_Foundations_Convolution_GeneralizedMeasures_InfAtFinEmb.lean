-- Prove2me | Definitions.hex_66.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_InfAtFinEmb
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_InfAtFinEmb
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:27:16.994482+00:00
-- url     : https://prove2.me/theorems/66cb9768-28a9-59ea-949f-10c30d795d04
-- title:
--   Inf At Fin Emb
-- statement:
--   Definitions and structural lemmas for Inf At Fin Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/InfAtFinEmb.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_RepOne
import Definitions.hex_4d.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_TensF
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_TensHt
import Definitions.hex_a0.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_WordHt
import Definitions.hex_54.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_PolyMem
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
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
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end SlopeTestRemainingChoices


