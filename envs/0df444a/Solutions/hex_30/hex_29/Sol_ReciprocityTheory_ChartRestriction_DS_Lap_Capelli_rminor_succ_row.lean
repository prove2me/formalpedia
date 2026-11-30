-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.rminor_succ_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T12:25:45.222936+00:00
-- url     : https://prove2.me/submissions/489ca906-ec69-4fde-b955-a63d079b5985

import Definitions.hex_f7.hex_a9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_CapelliCentralStatement
import Definitions.hex_df.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_BasicCycleRangeLastCastSucc
import Theorems.hex_a5.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_permIns_zero
import Theorems.hex_99.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_permIns_succ
import Theorems.hex_b2.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_sign_permIns
import Theorems.hex_41.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_sum_perm_succ
import Theorems.hex_b5.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_basic_zsmul_sign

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open ReciprocityTheory.ChartRestriction.DS
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰] {n : ℕ} (E : Fin n → Fin n → 𝒰)
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
theorem _root_.solution {p : ℕ} (R C : Fin (p + 1) → Fin n) (x : ℂ) :
    rminor E R C x = ∑ j : Fin (p + 1), ((-1 : ℂ) ^ (j : ℕ)) •
      (capEntry E (x - (p : ℂ)) (R 0) (C j) * rminor E (R ∘ Fin.succ) (C ∘ j.succAbove) x) := by
  have e1 : x - ((p : ℂ) + 1) + 1 = x - p := by ring
  have e2 : ∀ t : ℂ, x - (p : ℂ) + (t + 1) = x - p + 1 + t := fun t => by ring
  unfold rminor
  refine (sum_perm_succ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [sign_permIns, List.ofFn_succ, List.prod_cons, permIns_zero, permIns_succ, Fin.val_zero,
    Fin.val_succ, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, e1, e2, Function.comp_apply,
    basic_zsmul_sign]
end ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
