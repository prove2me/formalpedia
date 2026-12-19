-- Prove2me | Definitions.hex_65.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HasFinTraceSmul
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HasFinTraceSmul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:56:25.32987+00:00
-- url     : https://prove2.me/theorems/65b3d078-b2a0-5706-bd18-a5eeba03a6be
-- title:
--   Has Fin Trace Smul
-- statement:
--   Definitions and structural lemmas for Has Fin Trace Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/HasFinTraceSmul.lean

import Definitions.hex_4b.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TermEDefs
import Definitions.hex_e3.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactorAlt
import Definitions.hex_4e.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_UiwPow
import Definitions.hex_8f.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HopOloc
import Definitions.hex_5b.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OlocEx
import Definitions.hex_9f.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SideTrace
import Definitions.hex_3e.hex_43.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ZBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_7a.hex_42.Def_Development_AutomorphicArithmetic_TwistedTraces_IwahoriCompactOpenAndIwCosetIndicatorTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace
section Loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
end Loc


