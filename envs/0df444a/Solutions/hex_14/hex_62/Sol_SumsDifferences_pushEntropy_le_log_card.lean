-- Prove2me | solution 1 for SumsDifferences.pushEntropy_le_log_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:49.480074+00:00
-- url     : https://prove2.me/submissions/7f50e314-9634-4465-90ac-e1672d39445d

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
public import Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight
public import Theorems.hex_2c.hex_86.Thm_SumsDifferences_entropy_le_log_card

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq α] {s : Finset ι} {p : ι → ℝ} {f : ι → α}
    {t : Finset α} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hf : ∀ i ∈ s, f i ∈ t) : pushEntropy s p f ≤ Real.log #t := by
  have h1 : entropy (s.image f) (pushWeight s p f) ≤ Real.log #(s.image f) :=
    entropy_le_log_card (fun a _ => pushWeight_nonneg hp a)
      (by rw [sum_pushWeight, hsum])
  refine h1.trans ?_
  have hsub : s.image f ⊆ t := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact hf i hi
  have : (#(s.image f) : ℝ) ≤ #t := by exact_mod_cast Finset.card_le_card hsub
  have hne : s.Nonempty := by
    rcases Finset.eq_empty_or_nonempty s with h | h
    · rw [h] at hsum; simp at hsum
    · exact h
  exact Real.log_le_log (by exact_mod_cast (hne.image f).card_pos) this
end SumsDifferences
