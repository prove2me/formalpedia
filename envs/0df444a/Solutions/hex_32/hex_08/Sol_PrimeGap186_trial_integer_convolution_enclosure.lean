-- Prove2me | solution 1 for PrimeGap186.trial_integer_convolution_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:00:00.025981+00:00
-- url     : https://prove2.me/submissions/f9684198-4847-4782-80e4-4276d0ed2f00

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
open scoped BigOperators
set_option maxHeartbeats 1200000 in
theorem solution {ι : Type} [Fintype ι] (S : ℕ) (hS : 0 < S)
    (w l u p q : ι → ℕ) (x y : ι → ℝ)
    (hx : ∀ i, (l i:ℝ) ≤ S*x i ∧ S*x i ≤ u i)
    (hy : ∀ i, (p i:ℝ) ≤ S*y i ∧ S*y i ≤ q i) :
    let a := ∑ i, w i * l i * p i
    let b := ∑ i, w i * u i * q i
    let z := ∑ i, (w i:ℝ) * x i * y i
    (((a / S : ℕ) : ℝ) ≤ S*z) ∧ S*z ≤ (((b+S-1)/S : ℕ) : ℝ) := by
  intro a b z
  have hp : (0:ℝ) < S := by exact_mod_cast hS
  have lo : (a:ℝ) ≤ S * (S*z) := by
    unfold a z
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul (hx i).1 (hy i).1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hx i).1)
    exact (show (w i:ℝ)*l i*p i = w i*((l i:ℝ)*p i) by ring).le.trans
      ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (w i))).trans_eq (by ring))
  have hi : (S:ℝ) * (S*z) ≤ b := by
    unfold b z
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul (hx i).2 (hy i).2 ((Nat.cast_nonneg _).trans (hy i).1) (Nat.cast_nonneg _)
    exact le_trans (le_of_eq (by ring : (S:ℝ)*(S*(w i*x i*y i)) = w i*((S*x i)*(S*y i))))
      ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (w i))).trans_eq (by ring))
  constructor
  · apply le_of_mul_le_mul_left _ hp
    exact le_trans (by exact_mod_cast (Nat.mul_div_le a S)) lo
  · have hb : b ≤ S * ((b+S-1)/S) := by
      have h := Nat.mod_lt (b+S-1) hS
      have e := Nat.mod_add_div (b+S-1) S
      omega
    apply le_of_mul_le_mul_left _ hp
    exact hi.trans (by exact_mod_cast hb)
