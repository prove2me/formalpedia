-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.adjR_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:49:41.833428+00:00
-- url     : https://prove2.me/submissions/4cbdc115-ac6a-424c-a9f9-09dbfcea6cd1

import Definitions.hex_7f.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjA
import Definitions.hex_e7.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDTensKStable
import Definitions.hex_49.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjB
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_9e.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_tset_mem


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
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {ε : Fin n → Bool} {M : Submodule ℂ X} {ps : (Fin n → X) →ₗ[ℂ] X}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {x : X} {u u' : Fin n → X} (h : adjR ε M ps x u) (h' : adjR ε M ps x u') : u = u' := by
  funext c
  have hm : u c - u' c ∈ M := M.sub_mem (tset_mem.1 h.1 c) (tset_mem.1 h'.1 c)
  have h0 : inner ℂ (u c - u' c) (u c - u' c) = (0 : ℂ) := by
    rw [inner_sub_left, h.2 c _ hm, h'.2 c _ hm, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
end ReciprocityTheory.ChartRestriction.DS
