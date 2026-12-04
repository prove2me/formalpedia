-- Prove2me | solution 1 for Formalism.L2.S.Pv.ConvG.stepConvG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:43:27.174904+00:00
-- url     : https://prove2.me/submissions/fc45a749-bf43-492a-8004-6ed2638ed475

import Mathlib
import Definitions.hex_d3.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGOne
import Definitions.hex_f5.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGG
import Theorems.hex_2b.hex_bb.Thm_Formalism_L2_S_Pv_ConvG_double_integral_finite_diagonal
import Theorems.hex_4d.hex_4e.Thm_Formalism_L2_S_Pv_ConvG_convolution_integral_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ConvG
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.ConvG
theorem _root_.solution (hB : LocQuadGG_G) (hC : LocQuad1_G) : StepConvG := by
  intro D hG X u u' sc hsc
  exact ⟨fun c hc γ hγ => double_integral_finite_diagonal X u u' sc hsc (hB D hG X u u' sc hsc) c hc γ hγ,
    fun w => convolution_integral_finite X w (hC D hG X w)⟩
end Formalism.L2.S.Pv.ConvG
