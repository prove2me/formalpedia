-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gc_phSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:06:57.729172+00:00
-- url     : https://prove2.me/submissions/aeb7b6db-a94c-4314-941f-b96764335d5f

import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Theorems.hex_14.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_disj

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
theorem _root_.solution (ε : Fin n → Bool) {s : Finset (Fin (n * n))} (hs : s ⊆ lfPhysModes ε) :
    phSum (gcPh ε s) = ∑ k ∈ s \ (lowerWedgeAlt ε).1, modeWt ε (finProdFinEquiv.symm k) -
      ∑ k ∈ (lowerWedgeAlt ε).1 \ s, modeWt ε (finProdFinEquiv.symm k) := by
  unfold phSum gcPh
  rw [Finset.sum_union (gc_disj ε hs), Finset.sum_image (fun a _ b _ h => finProdFinEquiv.symm.injective h),
    Finset.sum_image (fun a _ b _ h => finProdFinEquiv.symm.injective
      (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hp := hs (Finset.mem_sdiff.1 hk).1
    simp only [lfPhysModes, mem_filter, mem_univ, true_and] at hp
    simp only [modeWt, if_pos hp]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hp := (lowerWedgeAlt ε).2 (Finset.mem_sdiff.1 hk).1
    simp only [lfPhysModes, mem_filter, mem_univ, true_and] at hp
    simp only [modeWt, if_pos hp, root, neg_sub]
end ReciprocityTheory.ChartRestriction.DS.TRGap
