-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a069623
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:10.70949+00:00
-- url     : https://prove2.me/submissions/e8310974-7909-4330-a105-8c3cdec81dd6

import Mathlib
import Definitions.hex_f5.hex_ca.Def_Sublemma_Rem_oeis_a069623

set_option autoImplicit false

open Problem
open Filter Asymptotics
open Classical

/-
A069623. Statement and first Lean proof by bnb9001 (#13042, #19517).
This proof replaces the logarithmic estimate by 1-13rm0d (#223158).
Credit: @science-prince (shorter proof)
Use two images of [1, floor(sqrt n)], one for squares and one for odd powers.
For (b+2)^(2t+3), encode the exponent and base in z = 2^t (2b+1).
The inequality (2b+1)^2 ≤ (b+2)^3 keeps z in the interval.
-/

open Filter Asymptotics Finset Problem

private theorem count_bound (n : ℕ) : a n ≤ 2 * n.sqrt := by
  classical
  let I := Icc 1 n.sqrt
  let f (z : ℕ) := (z / 2 ^ z.factorization 2 / 2 + 2) ^ (2 * z.factorization 2 + 3)
  have cover : (Icc 1 n).filter IsPerfectPower ⊆ I.image (· ^ 2) ∪ I.image f := by
    intro m hm
    obtain ⟨hm, b, k, hk, rfl⟩ := mem_filter.mp hm
    obtain ⟨hp, hn⟩ := mem_Icc.mp hm
    have sq (s : ℕ) (hs : s ^ 2 = b ^ k) : b ^ k ∈ I.image (· ^ 2) := by
      refine mem_image.mpr ⟨s, mem_Icc.mpr ⟨?_, Nat.le_sqrt.mpr ?_⟩, hs⟩
      · by_contra! h
        have : s = 0 := by omega
        simp [← hs, this] at hp
      · rwa [← pow_two, hs]
    rw [mem_union]
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inl (sq (b ^ t) (by rw [← pow_mul, mul_two]))
    rcases b with _ | (_ | b)
    · simp at hp
    · exact Or.inl (sq 1 (by simp))
    cases t with
    | zero => omega
    | succ t =>
      let z := 2 ^ t * (2 * b + 1)
      refine Or.inr (mem_image.mpr ⟨z, mem_Icc.mpr ⟨by change 0 < z; unfold z; positivity, ?_⟩, ?_⟩)
      · apply Nat.le_sqrt.mpr
        rw [← pow_two]
        refine le_trans ?_ hn
        calc
          z ^ 2 = (2 ^ t) ^ 2 * (2 * b + 1) ^ 2 := mul_pow _ _ _
          _ ≤ ((b + 2) ^ t) ^ 2 * (b + 2) ^ 3 := by
            apply Nat.mul_le_mul
            · gcongr; omega
            · nlinarith [Nat.zero_le (b ^ 3)]
          _ = _ := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
      · have v : z.factorization 2 = t := by
          unfold z
          rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
            Nat.factorization_pow_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (Nat.not_two_dvd_bit1 b), add_zero]
        unfold f
        rw [v, show z / 2 ^ t = 2 * b + 1 from Nat.mul_div_cancel_left _ (by positivity),
          show (2 * b + 1) / 2 = b by omega]
        congr 1
  calc
    a n ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le _ _
    _ ≤ I.card + I.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [I, two_mul]

theorem solution : (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => Real.sqrt n) := by
  refine IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact le_trans (by exact_mod_cast count_bound n : (a n : ℝ) ≤ 2 * n.sqrt)
    (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num))
