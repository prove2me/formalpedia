-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Dat.mul_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:57:00.3429+00:00
-- url     : https://prove2.me/submissions/c11591d7-8f43-401f-9201-944e09576e46

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Theorems.hex_0f.hex_2d.Thm_UpperTheory_ConvolutionTheory_R2_Dat_mkE_mul_bar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E)
open UpperTheory.ConvolutionTheory.R2.Dat
namespace UpperTheory.ConvolutionTheory.R2.Dat
theorem _root_.solution (z : A E) : z * D.bar z = am E (D.co z 0 ^ 2 - rt D.δ * D.co z 1 ^ 2) := by
  rw [← mkE_mul_bar, mkE_co]
end UpperTheory.ConvolutionTheory.R2.Dat
