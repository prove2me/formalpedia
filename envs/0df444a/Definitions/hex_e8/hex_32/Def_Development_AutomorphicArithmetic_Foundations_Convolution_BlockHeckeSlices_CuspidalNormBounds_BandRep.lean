-- Prove2me | Definitions.hex_e8.hex_32.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandRep
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandRep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:13:36.507403+00:00
-- url     : https://prove2.me/theorems/e8329fd7-fce5-5c1c-a72f-7c7256464b37
-- title:
--   Band Rep
-- statement:
--   Definitions and structural lemmas for Band Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/BandRep.lean

import Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
import Definitions.hex_ff.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RepOps
import Definitions.hex_a1.hex_90.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_AmpRep
import Definitions.hex_f0.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_AmpComm
import Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapZcMemOfE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
section SlopeTestRemainingChoices
open MeasureTheory GlobalTheory.CuspRep UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.C
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end SlopeTestRemainingChoices


