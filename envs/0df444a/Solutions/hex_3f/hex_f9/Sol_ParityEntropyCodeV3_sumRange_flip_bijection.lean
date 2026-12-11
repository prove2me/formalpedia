-- Prove2me | solution 1 for ParityEntropyCodeV3.sumRange_flip_bijection
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T14:01:12.31114+00:00
-- url     : https://prove2.me/submissions/b7f65c80-2baf-4251-ab26-4fa1539b646d

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
import Init.Data.Nat.Bitwise.Lemmas

private theorem p2m_xor_pow_eq_add (k x : Nat) (hx : x < 2 ^ k) :
    x ^^^ (2 ^ k) = x + 2 ^ k := by
  rw [← Nat.or_two_pow_eq_add_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst i
    simp [Nat.testBit_lt_two_pow hx]
  · simp [h]

open ParityEntropyCodeV3

private theorem p2m_sum_append (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun x => f (a + x)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [Nat.add_succ, sumRange, ih, sumRange, Int.add_assoc]

private theorem p2m_sum_congr (m : Nat) (f g : Nat → Int)
    (h : ∀ j, j < m → f j = g j) : sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumRange, sumRange, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h m (Nat.lt_succ_self m)]

private theorem p2m_xor_add_pow_low (k i x : Nat) (hi : i < k) (hx : x < 2 ^ k) :
    (x + 2 ^ k) ^^^ (2 ^ i) = (x ^^^ (2 ^ i)) + 2 ^ k := by
  have hmask : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by decide) hi
  have hbound : x ^^^ (2 ^ i) < 2 ^ k := Nat.xor_lt_two_pow hx hmask
  rw [← p2m_xor_pow_eq_add k x hx, ← p2m_xor_pow_eq_add k _ hbound,
    Nat.xor_assoc, Nat.xor_comm (2 ^ k) (2 ^ i), ← Nat.xor_assoc]

theorem solution (n i : Nat) (hi : i < n) (f : Nat → Int) :
    sumRange (2 ^ n) (fun x => f (x ^^^ (1 <<< i))) = sumRange (2 ^ n) f := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two, p2m_sum_append, p2m_sum_append]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | heq
    · congr 1
      · exact ih i h f
      · calc
          _ = sumRange (2 ^ n) (fun x => f (2 ^ n + (x ^^^ (2 ^ i)))) := by
            apply p2m_sum_congr
            intro x hx
            rw [Nat.add_comm (2 ^ n) x, p2m_xor_add_pow_low n i x h hx, Nat.add_comm (x ^^^ (2 ^ i))]
          _ = _ := ih i h (fun x => f (2 ^ n + x))
    · subst i
      have h1 : sumRange (2 ^ n) (fun x => f (x ^^^ (2 ^ n))) =
          sumRange (2 ^ n) (fun x => f (2 ^ n + x)) := by
        apply p2m_sum_congr
        intro x hx
        rw [p2m_xor_pow_eq_add n x hx, Nat.add_comm x]
      have h2 : sumRange (2 ^ n) (fun x => f ((2 ^ n + x) ^^^ (2 ^ n))) =
          sumRange (2 ^ n) f := by
        apply p2m_sum_congr
        intro x hx
        rw [Nat.add_comm (2 ^ n) x, ← p2m_xor_pow_eq_add n x hx,
          Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [h1, h2, Int.add_comm]
