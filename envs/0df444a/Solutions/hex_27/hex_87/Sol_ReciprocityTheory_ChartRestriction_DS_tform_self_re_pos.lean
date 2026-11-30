-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tform_self_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:50:29.880519+00:00
-- url     : https://prove2.me/submissions/b094fd52-ae99-4d89-a34e-3a984f60d8af

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Theorems.hex_06.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_tform_self_re
import Theorems.hex_23.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_tform_self_re_nonneg
import Theorems.hex_ec.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_tcoef_expand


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
theorem _root_.solution {y : TensorProduct ℂ M (Fock n)} (hy : y ≠ 0) : 0 < (tform y y).re := by
  rcases (tform_self_re_nonneg y).lt_or_eq with h | h
  · exact h
  exfalso
  rw [tform_self_re] at h
  have h0 : ∀ s, tcoef ((fockBasis n).coord s) y = 0 := by
    intro s
    have hs := (sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg ‖tco t y‖)).mp h.symm s (mem_univ s)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hs)
  apply hy
  rw [tcoef_expand y]
  exact sum_eq_zero fun s _ => by rw [h0 s, TensorProduct.zero_tmul]
end ReciprocityTheory.ChartRestriction.DS
