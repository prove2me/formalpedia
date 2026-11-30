-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gc_coord_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:49:37.819199+00:00
-- url     : https://prove2.me/submissions/47d8f93e-3746-4bed-8155-423c2245012a

import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Theorems.hex_20.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_lf_num_basis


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (x : Fin n × Fin n) (s : Finset (Fin (n * n))) :
    (fockBasis n).coord s ∘ₗ (cpFock x.1 x.2 ∘ₗ cmFock x.1 x.2) =
      (if finProdFinEquiv x ∈ s then (1 : ℂ) else 0) • (fockBasis n).coord s := by
  refine (fockBasis n).ext fun t => ?_
  simp only [LinearMap.comp_apply, lf_num_basis, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
  by_cases h : t = s
  · subst h
    split_ifs <;> simp
  · split_ifs <;> simp [Module.Basis.repr_self, h]
end ReciprocityTheory.ChartRestriction.DS.TRGap
