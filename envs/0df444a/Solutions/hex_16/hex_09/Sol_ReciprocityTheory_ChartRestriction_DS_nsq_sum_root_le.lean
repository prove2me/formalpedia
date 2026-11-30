-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.nsq_sum_root_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:28.180533+00:00
-- url     : https://prove2.me/submissions/c457df17-d222-465b-a24c-61276efd7e6a

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
import Theorems.hex_0b.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_oppCount_add
import Theorems.hex_fb.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_sum_root_apply
import Theorems.hex_9e.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_card_fst_le
import Theorems.hex_5a.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_card_snd_le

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
theorem _root_.solution (ε : Fin n → Bool) (Ph : Finset (Fin n × Fin n))
    (hnc : ∀ x ∈ Ph, ε x.1 ≠ ε x.2) :
    nsq (∑ x ∈ Ph, root x.1 x.2) ≤ n * Ph.card := by
  have hpt : ∀ c, (∑ x ∈ Ph, root x.1 x.2) c * (∑ x ∈ Ph, root x.1 x.2) c ≤
      (((Ph.filter fun x => x.1 = c).card : ℝ) + ((Ph.filter fun x => x.2 = c).card : ℝ)) *
        (oppCount ε c : ℝ) := by
    intro c
    rw [sum_root_apply]
    have h1 : ((Ph.filter fun x => x.1 = c).card : ℝ) ≤ oppCount ε c := by
      exact_mod_cast card_fst_le ε Ph hnc c
    have h2 : ((Ph.filter fun x => x.2 = c).card : ℝ) ≤ oppCount ε c := by
      exact_mod_cast card_snd_le ε Ph hnc c
    have h3 : (0 : ℝ) ≤ ((Ph.filter fun x => x.1 = c).card : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((Ph.filter fun x => x.2 = c).card : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg h3 h4, mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h4]
  have hfib : ∀ g : Fin n × Fin n → Fin n,
      ∑ c, ((Ph.filter fun x => g x = c).card : ℝ) * (oppCount ε c : ℝ) =
        ∑ x ∈ Ph, (oppCount ε (g x) : ℝ) := by
    intro g
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  calc nsq (∑ x ∈ Ph, root x.1 x.2)
        = ∑ c, (∑ x ∈ Ph, root x.1 x.2) c * (∑ x ∈ Ph, root x.1 x.2) c := rfl
    _ ≤ ∑ c, (((Ph.filter fun x => x.1 = c).card : ℝ) + ((Ph.filter fun x => x.2 = c).card : ℝ)) *
          (oppCount ε c : ℝ) := Finset.sum_le_sum fun c _ => hpt c
    _ = ∑ c, ((Ph.filter fun x => x.1 = c).card : ℝ) * (oppCount ε c : ℝ) +
          ∑ c, ((Ph.filter fun x => x.2 = c).card : ℝ) * (oppCount ε c : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = ∑ x ∈ Ph, (oppCount ε x.1 : ℝ) + ∑ x ∈ Ph, (oppCount ε x.2 : ℝ) := by
        rw [hfib Prod.fst, hfib Prod.snd]
    _ = ∑ x ∈ Ph, (n : ℝ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x hx => oppCount_add ε (hnc x hx)
    _ = n * Ph.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
end ReciprocityTheory.ChartRestriction.DS
