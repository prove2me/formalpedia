-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Dat.am_ideleNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:12:23.695482+00:00
-- url     : https://prove2.me/submissions/7ab1bacc-6ed2-4890-ab84-da279aefd59e

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Theorems.hex_02.hex_02.Thm_UpperTheory_ConvolutionTheory_R2_Dat_mul_bar
import Theorems.hex_b9.hex_1d.Thm_UpperTheory_ConvolutionTheory_R2_Dat_coe_ideleNorm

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
theorem _root_.solution (z : (A E)ˣ) : am E ((ideleNorm F E z : (A F)ˣ) : A F) = z * D.bar z := by rw [D.coe_ideleNorm, mul_bar]
end UpperTheory.ConvolutionTheory.R2.Dat
