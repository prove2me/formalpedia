-- Prove2me | Definitions.hex_71.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillCore
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillCore
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T02:21:04.079067+00:00
-- url     : https://prove2.me/theorems/71410c37-f348-50f8-a442-88ec4efad3e8
-- title:
--   Kill Core
-- statement:
--   Definitions and structural lemmas for Kill Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/KillCore.lean

import Definitions.hex_95.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ASmooth
import Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
import Definitions.hex_50.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp
import Definitions.hex_ff.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RepOps
import Definitions.hex_a1.hex_90.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_AmpRep
import Definitions.hex_e8.hex_32.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandRep
import Definitions.hex_e6.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_EvExSub
import Definitions.hex_c6.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_GenPiecesK
import Definitions.hex_d2.hex_82.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ExistsFinMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField MvPolynomial Filter Topology UpperTheory.ConvolutionTheory PositivityTheory.Rg.Fx GlobalTheory.CuspRep
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core
namespace UpperTheory.ConvolutionTheory.BW
open Op
section Abs
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Abs
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
end UpperTheory.ConvolutionTheory.BW


