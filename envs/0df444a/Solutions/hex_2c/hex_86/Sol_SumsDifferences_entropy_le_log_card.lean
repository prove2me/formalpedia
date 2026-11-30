-- Prove2me | solution 1 for SumsDifferences.entropy_le_log_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:19.929074+00:00
-- url     : https://prove2.me/submissions/fefd27fe-723f-4a73-b845-d9267a75c99d

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Theorems.hex_92.hex_b2.Thm_SumsDifferences_entropy_le_of_gibbs

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) : entropy s p ≤ Real.log #s := by
  have hne : s.Nonempty := by
    rcases Finset.eq_empty_or_nonempty s with h | h
    · rw [h] at hsum; simp at hsum
    · exact h
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hne.card_pos
  have hq : ∑ _i ∈ s, ((#s : ℝ))⁻¹ ≤ ∑ i ∈ s, p i := by
    rw [Finset.sum_const, nsmul_eq_mul, hsum]
    simp [mul_inv_cancel₀ hcard.ne']
  have h := entropy_le_of_gibbs (q := fun _ => ((#s : ℝ))⁻¹) hp
    (fun _ _ => by positivity) (fun _ _ _ => by positivity) hq
  refine h.trans_eq ?_
  have : ∀ i ∈ s, -(p i * Real.log ((#s : ℝ))⁻¹) = p i * Real.log #s := by
    intro i _
    rw [Real.log_inv]; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum, one_mul]
end SumsDifferences
