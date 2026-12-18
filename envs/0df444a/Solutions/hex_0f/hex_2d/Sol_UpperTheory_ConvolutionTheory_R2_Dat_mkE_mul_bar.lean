-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Dat.mkE_mul_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:43:21.903962+00:00
-- url     : https://prove2.me/submissions/41ec06b6-b1e1-40a4-9eac-ea328b75bb85

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Theorems.hex_ff.hex_f2.Thm_UpperTheory_ConvolutionTheory_R2_Dat_mkE_mul
import Theorems.hex_7e.hex_60.Thm_UpperTheory_ConvolutionTheory_R2_Dat_bar_mkE
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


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
theorem _root_.solution (u t : A F) : D.mkE u t * D.bar (D.mkE u t) = am E (u ^ 2 - rt D.δ * t ^ 2) := by
  rw [bar_mkE, mkE_mul, ← D.mkE_base]; congr 1 <;> ring
end UpperTheory.ConvolutionTheory.R2.Dat
