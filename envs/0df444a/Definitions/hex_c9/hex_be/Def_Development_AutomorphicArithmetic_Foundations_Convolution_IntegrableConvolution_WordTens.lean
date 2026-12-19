-- Prove2me | Definitions.hex_c9.hex_be.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_WordTens
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_WordTens
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:18:25.987233+00:00
-- url     : https://prove2.me/theorems/c9be8076-34f3-5d53-b17d-d03bf4fb0992
-- title:
--   Word Tens
-- statement:
--   Definitions and structural lemmas for Word Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/WordTens.lean

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ThickFrames
import Definitions.hex_38.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LactTens
import Definitions.hex_12.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LactCv
import Definitions.hex_8f.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_PositionOf
import Definitions.hex_f4.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmoothAlt
import Definitions.hex_e4.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CvPowers
import Definitions.hex_78.hex_38.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CvBasic
import Definitions.hex_99.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JUnique
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
import Definitions.hex_d9.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LactLaws
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Geo
open scoped ComplexConjugate
namespace UpperTheory.ConvolutionTheory.L1
section One
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable [IsTotallyComplex K]
end One
section Two
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E ≃ₐ[F] E} {m : ℕ} {D : InfD σ m} {n : ℕ} {νE : Measure (archGroup E n)} [νE.IsHaarMeasure]
  {νF : Measure (archGroup F n)} [νF.IsHaarMeasure] {b a : TI F n} {aE : TI E n} {aF : TI F n}
variable [IsTotallyComplex F] [IsTotallyComplex E]
end Two
end UpperTheory.ConvolutionTheory.L1


