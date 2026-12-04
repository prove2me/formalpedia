-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.K.g0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:14:33.240487+00:00
-- url     : https://prove2.me/submissions/fd8d83b5-680e-48c9-9b14-9cb9dcedcd32

import Definitions.hex_13.hex_37.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalAdEq
import Definitions.hex_50.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistExAlt
import Definitions.hex_3f.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdBasic
import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_e6.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_Imports
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_3b.hex_67.Thm_UpperTheory_ConvolutionTheory_K_adBasic
import Theorems.hex_df.hex_8e.Thm_UpperTheory_ConvolutionTheory_K_galAdEq
import Theorems.hex_77.hex_00.Thm_UpperTheory_ConvolutionTheory_K_galTwistEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.K
namespace UpperTheory.ConvolutionTheory.K
theorem _root_.solution :
    G0 := by
  refine ⟨fun F E _ _ _ _ _ _ σ _ n _ μ _ => ?_, fun F _ _ n μ _ g => ?_⟩
  · obtain ⟨θ, h⟩ := galTwistEx E n μ σ.toRingEquiv
    exact ⟨θ, fun g => by rw [galAdEq]; exact h g⟩
  · rw [galAdEq]
    ext i j : 2
    exact ((adBasic F).2.1 _).symm
end UpperTheory.ConvolutionTheory.K
