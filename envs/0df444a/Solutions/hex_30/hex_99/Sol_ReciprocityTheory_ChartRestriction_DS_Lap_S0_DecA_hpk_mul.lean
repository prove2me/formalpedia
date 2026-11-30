-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.hpk_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:01:33.402903+00:00
-- url     : https://prove2.me/submissions/39fd3a7b-da52-4e26-ba49-ee17bca77e96

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Theorems.hex_f3.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_hpk_apply
import Theorems.hex_e3.hex_80.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_sg_lt
import Theorems.hex_2e.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_sg_sg
import Theorems.hex_fb.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_sg_rk
import Theorems.hex_9f.hex_44.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_hpk_apply__2792dec69cea

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
theorem _root_.solution (k r : ℕ) : Hpk k r * Hpk k r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨sg k r i.val, sg_lt i.2⟩ : Fin _)]
  · rw [hpk_apply k r i ⟨sg k r i.val, sg_lt i.2⟩, hpk_apply' k r _ (sg_lt i.2) j, sg_sg i.2, Matrix.one_apply,
      if_pos (show ((⟨sg k r i.val, sg_lt i.2⟩ : Fin (2 * r + k + 1)).val = sg k r i.val) from rfl)]
    have hs := sg_rk (k := k) (r := r) i.2
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
      by_cases h : i.val = r + k
      · rw [if_pos h, if_pos (hs.2 h)]; norm_num
      · rw [if_neg h, if_neg (fun h' => h (hs.1 h'))]; norm_num
    · rw [if_neg hij, if_neg (fun h : j.val = i.val => hij (Fin.ext h.symm)), mul_zero]
  · intro b _ hb; rw [hpk_apply k r i b, if_neg (fun h => hb (Fin.ext h)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
