-- Prove2me | Definitions.hex_eb.hex_60.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_SumSmulApply
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_SumSmulApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:47:27.053929+00:00
-- url     : https://prove2.me/theorems/eb609fb9-12f0-5517-8fac-b7c0bafba6d6
-- title:
--   Sum Smul Apply
-- statement:
--   Definitions and structural lemmas for Sum Smul Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/SumSmulApply.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_0c.hex_33.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsCompactFundamentalSetOfHeightLe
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
namespace UpperTheory.ConvolutionTheory.GM
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
end
end UpperTheory.ConvolutionTheory.GM


