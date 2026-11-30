-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_continuous_gradMat_1619cd307873
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:26.712073+00:00
-- url     : https://prove2.me/submissions/210687e6-f318-4241-bfae-4e38898eccf0

import Mathlib
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_c7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartCutoffEnergy
import Definitions.hex_de.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyCocycle
import Definitions.hex_fc.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergySwap
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
import Theorems.hex_4f.hex_17.Thm_ReciprocityTheory_AnForm_A_dz_cplx
import Theorems.hex_2f.hex_56.Thm_ReciprocityTheory_AnForm_A_dzb_cplx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A Matrix MeasureTheory Filter Topology
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
theorem _root_.solution {v w : (Fin D → ℂ) → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    Continuous (gradMat v w) := by
  have hv' : ∀ a, Continuous fun z => fderiv ℝ v z a := fun a =>
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw' : ∀ a, Continuous fun z => fderiv ℝ w z a := fun a =>
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine continuous_pi fun j => continuous_pi fun k => ?_
  simp only [gradMat, dz_cplx, dzb_cplx]
  exact (((Complex.continuous_ofReal.comp (hv' _)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (hv' _)))).div_const 2).mul
    (((Complex.continuous_ofReal.comp (hw' _)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hw' _)))).div_const 2)
end GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
