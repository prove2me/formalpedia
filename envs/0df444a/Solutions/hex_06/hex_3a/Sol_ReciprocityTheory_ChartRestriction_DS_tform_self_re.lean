-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tform_self_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:22:39.375055+00:00
-- url     : https://prove2.me/submissions/cb505017-5f87-490c-9f0d-cca6e3690b00

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA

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
theorem _root_.solution (y : TensorProduct ℂ M (Fock n)) : (tform y y).re = ∑ s, ‖tco s y‖ ^ 2 := by
  unfold tform
  rw [Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast
end ReciprocityTheory.ChartRestriction.DS
