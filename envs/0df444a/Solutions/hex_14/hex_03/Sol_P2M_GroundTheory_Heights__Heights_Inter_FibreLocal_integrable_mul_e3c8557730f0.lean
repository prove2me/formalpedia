-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_mul_e3c8557730f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:33:37.025303+00:00
-- url     : https://prove2.me/submissions/c357d483-1e8e-4539-a0dd-0149e5798874

import Mathlib
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
import Definitions.hex_eb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaB
import Definitions.hex_c5.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Assembly
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
import Theorems.hex_80.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_kernel_d5d02e714d78
import Theorems.hex_b6.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_kernel_6c9cb51e51b8
import Theorems.hex_44.hex_27.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_term_92ece38b2603
import Theorems.hex_46.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_kernel_e639ffba81da
import Theorems.hex_f1.hex_90.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_term_aee91570f89f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.FibreLocal
namespace GroundTheory.Heights₂.Heights.Inter.FibreLocal
attribute [local instance] _root_.GroundTheory.Heights₂.Heights.Inter.FibreLocal.isProbabilityMeasure_sphere
theorem _root_.solution (f : S2 × S2 → ℝ) (hf : Continuous f) :
    Integrable (fun p : S2 × S2 =>
      (1 / 2 : ℝ) * Real.log ((1 - inner ℝ (p.1 : E3) (p.2 : E3)) / 2) * f p)
      (sphereMeasure.prod sphereMeasure) :=
  FlagBundles.FibreIntegralInvariant.integrable_term integrable_kernel f hf
end GroundTheory.Heights₂.Heights.Inter.FibreLocal
