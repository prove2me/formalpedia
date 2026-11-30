-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.detP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:29:22.23188+00:00
-- url     : https://prove2.me/submissions/a53b01c2-95e7-4819-897c-19da2a1ecb6a

import Definitions.hex_a4.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPaHadApply
import Definitions.hex_5b.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ShcAdC
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Theorems.hex_38.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_prod_shc_sq_eq_Jac_pow
import Theorems.hex_12.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_fderiv_shcAdC
import Theorems.hex_79.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_det_shcAdCL_pos
import Theorems.hex_9b.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_shc_pos
import Theorems.hex_84.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_detPa
import Theorems.hex_fb.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_detPb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (y : PCoord ε → ℂ) :
    LinearMap.det ((fderiv ℝ (shcAdC y) 0 : (PCoord ε → ℂ) →L[ℝ] (PCoord ε → ℂ)) :
      (PCoord ε → ℂ) →ₗ[ℝ] (PCoord ε → ℂ)) = Jac y := by
  have h4 := (detPb y).symm.trans ((detPa y).trans (PolarJacobianDeterminant.prod_shc_sq_eq_Jac_pow y))
  have hpos : 0 < LinearMap.det ((fderiv ℝ (shcAdC y) 0 : (PCoord ε → ℂ) →L[ℝ] (PCoord ε → ℂ)) :
      (PCoord ε → ℂ) →ₗ[ℝ] (PCoord ε → ℂ)) := by
    rw [PolarJacobianDeterminant.fderiv_shcAdC, LinearMap.coe_toContinuousLinearMap]
    exact PolarJacobianDeterminant.det_shcAdCL_pos y
  have hJ : 0 ≤ Jac y := Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ =>
    (PolarJacobianDeterminant.shc_pos _).le
  exact (pow_left_inj₀ hpos.le hJ (by norm_num)).mp h4
end ReciprocityTheory.ChartRestriction.DS
