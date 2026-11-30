-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_repr_cm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:37:03.58886+00:00
-- url     : https://prove2.me/submissions/fdab135f-c177-4612-be84-6eb76beafbf5

import Definitions.hex_b3.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeA
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Theorems.hex_3d.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cp_basis_of_mem
import Theorems.hex_97.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cm_basis_of_not_mem
import Theorems.hex_2e.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cp_cm_basis
import Theorems.hex_c7.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cm_basis_of_mem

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
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (x : Fin n × Fin n) (S T : Finset (Fin (n * n))) :
    (fockBasis n).repr (cmFock x.1 x.2 (fockBasis n S)) T =
      (fockBasis n).repr (cpFock x.1 x.2 (fockBasis n T)) S := by
  by_cases hT : finProdFinEquiv x ∈ T
  · rw [lf_cp_basis_of_mem hT, map_zero, Finsupp.zero_apply]
    by_cases hS : finProdFinEquiv x ∈ S
    · obtain ⟨σ, -, h1, -⟩ := lf_cm_basis_of_mem hS
      rw [h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
      intro h
      rw [← h] at hT
      exact Finset.notMem_erase _ _ hT
    · rw [lf_cm_basis_of_not_mem hS, map_zero, Finsupp.zero_apply]
  · obtain ⟨τ, -, h1, h2⟩ := lf_cp_cm_basis hT
    rw [h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hST : insert (finProdFinEquiv x) T = S
    · subst hST
      rw [if_pos rfl, h2, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_pos rfl]
    · rw [if_neg hST, smul_zero]
      by_cases hS : finProdFinEquiv x ∈ S
      · obtain ⟨σ, -, h3, -⟩ := lf_cm_basis_of_mem hS
        rw [h3, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
        intro h
        apply hST
        rw [← h, Finset.insert_erase hS]
      · rw [lf_cm_basis_of_not_mem hS, map_zero, Finsupp.zero_apply]
end ReciprocityTheory.ChartRestriction.DS
