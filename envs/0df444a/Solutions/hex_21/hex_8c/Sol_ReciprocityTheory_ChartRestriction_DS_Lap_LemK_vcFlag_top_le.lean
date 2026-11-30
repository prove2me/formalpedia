-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcFlag_top_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:03:20.444134+00:00
-- url     : https://prove2.me/submissions/1fc2e0e7-0018-4ac5-8a97-d9977eaaa13c

import Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
import Definitions.hex_bb.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeB
import Theorems.hex_e2.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcFlag_stable
import Theorems.hex_f4.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcFlag_gen
import Theorems.hex_d1.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_genSub_le
import Theorems.hex_ec.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_genSub_stable
import Theorems.hex_54.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_le_genSub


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
variable (T : Fin n → Fin n → Module.End ℂ U) (g : Fin n → U) (r : Fin n → ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {j : ℕ} {s : Fin n} (hr : Function.Injective r) (hj : r s = j) :
    vcFlag T g r j ≤ genSub T (Submodule.span ℂ {g s}) ⊔ vcFlag T g r (j + 1) := by
  refine vc_genSub_le T _ _ ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    have ht' : j ≤ r t := ht
    rcases eq_or_lt_of_le ht' with h | h
    · have hts : t = s := hr (by omega)
      subst hts
      exact Submodule.mem_sup_left (vc_le_genSub T _ (Submodule.mem_span_singleton_self _))
    · exact Submodule.mem_sup_right (vcFlag_gen T g r h)
  · intro a b x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (vc_genSub_stable T _ a b hy) (vcFlag_stable T g r _ a b z hz)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
