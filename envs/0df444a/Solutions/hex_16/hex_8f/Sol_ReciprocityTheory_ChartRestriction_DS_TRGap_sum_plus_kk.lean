-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.sum_plus_kk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:18:22.902248+00:00
-- url     : https://prove2.me/submissions/4ce3c436-5ad2-4c0b-ab2b-314454f3d216

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
import Theorems.hex_21.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_kset_entry_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (c j : Fin n)
    (h : ε c = true ∨ ε j = true) :
    ∑ i ∈ plusIdx ε, k c i * star (k j i) = if c = j then 1 else 0 := by
  have hkk : k * kᴴ = 1 := by
    have := hk.1
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at this
    exact this
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · have := congrFun (congrFun hkk c) j
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
    exact this
  · intro i _ hi
    have hi' : ε i = false := by simpa [plusIdx] using hi
    rcases h with h | h
    · rw [kset_entry_zero hk (by rw [h, hi']; decide), zero_mul]
    · rw [kset_entry_zero hk (i := j) (by rw [h, hi']; decide), star_zero, mul_zero]
end ReciprocityTheory.ChartRestriction.DS.TRGap
