-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.D.galExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:51:39.779027+00:00
-- url     : https://prove2.me/submissions/85a805f0-be8d-4791-963f-13f2a6e052a2

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_f9.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalExt
import Theorems.hex_19.hex_f6.Thm_UpperTheory_ConvolutionTheory_D_galBase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.D.GalExt := by
  intro F E k _ _ _ _ _ σ q h
  exact (UpperTheory.ConvolutionTheory.D.galBase F E k σ q h).2.2.2
end UpperTheory.ConvolutionTheory.D
