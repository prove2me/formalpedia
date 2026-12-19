-- Prove2me | Definitions.hex_38.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LactTens
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LactTens
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:10:20.859763+00:00
-- url     : https://prove2.me/theorems/38522688-257a-5ae3-a168-32eec40c04a8
-- title:
--   Lact Tens
-- statement:
--   Definitions and structural lemmas for Lact Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/LactTens.lean

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_99.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JUnique
import Definitions.hex_ab.hex_34.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LactGen
import Definitions.hex_d9.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LactLaws
import Definitions.hex_f4.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmoothAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Geo PositivityTheory.Rg.Fx
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
namespace UpperTheory.ConvolutionTheory.L1
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E ≃ₐ[F] E} {m : ℕ} {D : InfD σ m} {n : ℕ}
end
end UpperTheory.ConvolutionTheory.L1


