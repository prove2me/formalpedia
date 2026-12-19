-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.cap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T04:26:05.047648+00:00
-- url     : https://prove2.me/submissions/7a6d42d4-4e58-4447-a98c-823ea9e3c5b8

import Definitions.hex_58.hex_60.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_CapOf
import Definitions.hex_7c.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_LieLift
import Definitions.hex_58.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_MoveE
import Definitions.hex_9d.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_Cap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8e.hex_9c.Thm_UpperTheory_ConvolutionTheory_R2_Ff_lieLift
import Theorems.hex_42.hex_5b.Thm_UpperTheory_ConvolutionTheory_R2_Ff_moveE
import Theorems.hex_ff.hex_3b.Thm_UpperTheory_ConvolutionTheory_R2_Fo_capOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (M : Meas F) (π : TR.CuspSub F 2), St.Cap W M π :=
  fun F E _ _ _ _ _ _ _ D W M π =>
    Fo.capOf F E D W M π (fun O => Ff.lieLift F E D O W M π) fun O => Ff.moveE F E D O W M π
end UpperTheory.ConvolutionTheory.R2
