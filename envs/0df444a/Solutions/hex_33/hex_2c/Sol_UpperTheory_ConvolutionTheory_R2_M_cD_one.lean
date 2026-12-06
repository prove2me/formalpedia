-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.M.cD_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:44:46.930116+00:00
-- url     : https://prove2.me/submissions/5a96e623-9497-40db-9379-c344dbfcf8dd

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_6e.hex_03.Def_GroundTheory_HeightsAndTheta_Theta_FundDomain
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Theorems.hex_f6.hex_9f.Thm_P2M_UpperTheory_ConvolutionTheory_R2_M_gl_cD__eb502aeaf2f2
import Theorems.hex_55.hex_fa.Thm_UpperTheory_ConvolutionTheory_R2_M_dM_one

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
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open scoped Classical ENNReal NNReal Pointwise
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
open UpperTheory.ConvolutionTheory.R2.M
namespace UpperTheory.ConvolutionTheory.R2.M
theorem _root_.solution (g : G1 F) : cD 1 g = g := gl_inj (by rw [gl_cD', dM_one]; group)
end UpperTheory.ConvolutionTheory.R2.M
