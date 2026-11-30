-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tform_dOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:59:40.050131+00:00
-- url     : https://prove2.me/submissions/9cb64bc5-d677-4ffd-a7fa-c96cbbf7b4b0

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Theorems.hex_34.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_tform_sum_left
import Theorems.hex_f5.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_tform_sum_right
import Theorems.hex_33.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_tform_neg_right
import Theorems.hex_5a.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_tform_eT
import Theorems.hex_dd.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_tform_cpT
import Theorems.hex_f6.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_eT_commutesCAR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} (hU : IsInfUnitary ε E)
    (y y' : TensorProduct ℂ M (Fock n)) :
    tform (dOp ε (eT E) cpT y) y' = tform y (dOp' ε (eT E) cmT y') := by
  unfold dOp dOp'
  simp only [LinearMap.sum_apply, LinearMap.neg_apply, tform_sum_left, tform_neg_right, tform_sum_right,
    Module.End.mul_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun a ha => ?_
  simp only [plusIdx, minusIdx, mem_filter, mem_univ, true_and] at hi ha
  rw [tform_eT hU, tform_cpT]
  have hc : cmT i a (eT E i a y') = eT E i a (cmT i a y') := by
    have := LinearMap.congr_fun ((eT_commutesCAR (n := n) E) i a i a).2 y'
    simp only [Module.End.mul_apply] at this
    exact this.symm
  rw [hc]
  simp [adjSign, hi, ha]
end ReciprocityTheory.ChartRestriction.DS
