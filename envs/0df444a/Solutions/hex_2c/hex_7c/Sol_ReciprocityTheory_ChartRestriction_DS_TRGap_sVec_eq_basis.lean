-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.sVec_eq_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:49:20.314149+00:00
-- url     : https://prove2.me/submissions/afc69656-5908-40c3-aae0-700938ccdc91

import Definitions.hex_44.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Theorems.hex_54.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gs_perm_prod
import Theorems.hex_3a.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_lfa_basis_list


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
theorem _root_.solution (ε : Fin n → Bool) : ∃ c : ℂ, c ≠ 0 ∧ sVec ε = c • fockBasis n (sIdx ε) := by
  have hp : (sModes ε).toList.Perm
      (List.ofFn fun i => finProdFinEquiv.symm ((sIdx ε).orderEmbOfFin rfl i)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
    · rw [List.nodup_ofFn]
      intro i j h
      exact ((sIdx ε).orderEmbOfFin rfl).injective (finProdFinEquiv.symm.injective h)
    · ext y
      rw [List.mem_toFinset, List.mem_toFinset, Finset.mem_toList, List.mem_ofFn]
      constructor
      · intro hy
        have hm : finProdFinEquiv y ∈ sIdx ε := Finset.mem_map_of_mem _ hy
        have hr : finProdFinEquiv y ∈ Set.range ((sIdx ε).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hm
        obtain ⟨i, hi⟩ := hr
        exact ⟨i, by rw [hi]; simp⟩
      · rintro ⟨i, rfl⟩
        have hm := (sIdx ε).orderEmbOfFin_mem rfl i
        obtain ⟨a, ha, hae⟩ := Finset.mem_map.1 hm
        rw [← hae]
        simpa using ha
  obtain ⟨σ, hσ, e⟩ := gs_perm_prod hp
  refine ⟨σ, by rcases hσ with rfl | rfl <;> norm_num, ?_⟩
  rw [lfa_basis_list]
  exact e
end ReciprocityTheory.ChartRestriction.DS.TRGap
