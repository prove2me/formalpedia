-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfD_cnt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:05:31.402195+00:00
-- url     : https://prove2.me/submissions/e3e4dda6-4636-43eb-83a0-e3d66fb63752

import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_ab.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylPos
import Definitions.hex_46.hex_66.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CarSumSqZeroOfAnti
import Definitions.hex_2a.hex_37.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockD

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
theorem _root_.solution (P : Fin n → Prop) [DecidablePred P] {a b : Fin n} (hab : a < b) :
    (univ.filter fun c => a < c ∧ P c).card + (univ.filter fun c => c < b ∧ P c).card =
      (univ.filter fun c => c < a ∧ P c).card + (univ.filter fun c => b < c ∧ P c).card +
        2 * (univ.filter fun c => a < c ∧ c < b ∧ P c).card +
        (univ.filter fun c => c = a ∧ P c).card + (univ.filter fun c => c = b ∧ P c).card := by
  have key : ∀ c : Fin n, ((if a < c ∧ P c then 1 else 0) + (if c < b ∧ P c then 1 else 0) : ℕ) =
      (if c < a ∧ P c then 1 else 0) + (if b < c ∧ P c then 1 else 0) +
        2 * (if a < c ∧ c < b ∧ P c then 1 else 0) + (if c = a ∧ P c then 1 else 0) +
        (if c = b ∧ P c then 1 else 0) := by
    intro c
    rcases lt_trichotomy c a with hca | rfl | hac
    · have h1 : ¬ a < c := not_lt_of_gt hca
      have h2 : c < b := hca.trans hab
      have h3 : ¬ b < c := not_lt_of_gt h2
      have h4 : c ≠ a := hca.ne
      have h5 : c ≠ b := h2.ne
      by_cases hP : P c <;> simp [h1, h2, h3, h4, h5, hca, hP]
    · have h3 : ¬ b < c := not_lt_of_gt hab
      have h5 : c ≠ b := hab.ne
      by_cases hP : P c <;> simp [hab, h3, h5, hP]
    · rcases lt_trichotomy c b with hcb | rfl | hbc
      · have h1 : ¬ c < a := not_lt_of_gt hac
        have h3 : ¬ b < c := not_lt_of_gt hcb
        have h4 : c ≠ a := hac.ne'
        have h5 : c ≠ b := hcb.ne
        by_cases hP : P c <;> simp [hac, hcb, h1, h3, h4, h5, hP]
      · have h1 : ¬ c < a := not_lt_of_gt hac
        have h4 : c ≠ a := hac.ne'
        by_cases hP : P c <;> simp [hac, h1, h4, hP]
      · have h1 : ¬ c < a := not_lt_of_gt hac
        have h2 : ¬ c < b := not_lt_of_gt hbc
        have h4 : c ≠ a := hac.ne'
        have h5 : c ≠ b := hbc.ne'
        by_cases hP : P c <;> simp [hac, hbc, h1, h2, h4, h5, hP]
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun c _ => key c)
end ReciprocityTheory.ChartRestriction.DS
