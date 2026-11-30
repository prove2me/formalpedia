-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.straight_crossed_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:09:57.042639+00:00
-- url     : https://prove2.me/submissions/20a6fe68-1a53-43db-ab4f-468aacf45959

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RamanujanLiftTower136.Tower.SC136

variable (n : ℕ)

lemma two_pow_succ_cast : ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 1))) = 0 := ZMod.natCast_self _

lemma val_decomp (x : ZMod (2 ^ (n + 1))) :
    x.val % 2 ^ n + (x.val / 2 ^ n) * 2 ^ n = x.val ∧ x.val / 2 ^ n < 2 := by
  have hlt : x.val < 2 ^ (n + 1) := ZMod.val_lt x
  constructor
  · rw [Nat.mod_add_div' ]
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]; have h2 : (2:ℕ) ^ (n + 1) = 2 * 2 ^ n := by ring
    linarith

lemma cast_val (x : ZMod (2 ^ (n + 1))) : ((x.val : ℕ) : ZMod (2 ^ (n + 1))) = x :=
  ZMod.natCast_zmod_val x

lemma val_cast (v : ℕ) (hv : v < 2 ^ (n + 1)) : ((v : ZMod (2 ^ (n + 1)))).val = v :=
  ZMod.val_cast_of_lt hv

theorem rot_rule (F : ZMod (2 ^ (n + 1)) → ZMod (2 ^ (n + 1)))
    (hF : ∀ s, F (s + 2 ^ n) = F s + 2 ^ n) (t b : ℕ) (hb : b < 2) :
    F ((t + b * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) =
      (((F t).val % 2 ^ n + ((b + (F t).val / 2 ^ n) % 2) * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
  obtain ⟨hdec, hd⟩ := val_decomp n (F t)
  set v := (F t).val with hv
  set lo := v % 2 ^ n
  set d := v / 2 ^ n
  have hFt : F (t : ZMod (2 ^ (n + 1))) = ((lo + d * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
    rw [hdec, hv, cast_val]
  interval_cases b
  · simp only [zero_mul, add_zero, zero_add, Nat.mod_eq_of_lt hd]
    exact hFt
  · have h1 : ((t + 1 * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = (t : ZMod (2 ^ (n + 1))) + 2 ^ n := by
      push_cast; ring
    rw [h1, hF, hFt]
    interval_cases d
    · norm_num
    · have h2 : ((lo + 1 * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) + 2 ^ n =
          ((lo : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 1))) := by
        push_cast; ring
      rw [h2, two_pow_succ_cast]; norm_num

theorem reverse_bit (F G : ZMod (2 ^ (n + 1)) → ZMod (2 ^ (n + 1)))
    (hGF : ∀ s, G (F s) = s) (hF : ∀ s, F (s + 2 ^ n) = F s + 2 ^ n) (t : ℕ) (ht : t < 2 ^ n) :
    (G (((F t).val % 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))).val / 2 ^ n = (F t).val / 2 ^ n ∧
    (G (((F t).val % 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))).val % 2 ^ n = t := by
  obtain ⟨hdec, hd⟩ := val_decomp n (F t)
  set v := (F t).val with hv
  set lo := v % 2 ^ n
  set d := v / 2 ^ n
  have hFt : F (t : ZMod (2 ^ (n + 1))) = ((lo + d * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
    rw [hdec, hv, cast_val]
  have hN : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : n < n + 1)
  interval_cases d
  · have : ((lo : ℕ) : ZMod (2 ^ (n + 1))) = F t := by rw [hFt]; simp
    rw [this, hGF, val_cast n t (by omega)]
    exact ⟨Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht⟩
  · have hF2 : F ((t + 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = ((lo : ℕ) : ZMod (2 ^ (n + 1))) := by
      have h1 : ((t + 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) = (t : ZMod (2 ^ (n + 1))) + 2 ^ n := by
        push_cast; ring
      rw [h1, hF, hFt]
      have h2 : ((lo + 1 * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) + 2 ^ n =
          ((lo : ℕ) : ZMod (2 ^ (n + 1))) + ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 1))) := by
        push_cast; ring
      rw [h2, two_pow_succ_cast, add_zero]
    have hlt2 : t + 2 ^ n < 2 ^ (n + 1) := by
      have h2 : (2:ℕ) ^ (n + 1) = 2 * 2 ^ n := by ring
      linarith
    rw [← hF2, hGF, val_cast n (t + 2 ^ n) hlt2]
    constructor
    · rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt ht]
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt ht]

end RamanujanLiftTower136.Tower.SC136

open RamanujanLiftTower136.Tower.SC136 in
theorem solution :
    ∀ (n : ℕ) (F G : ZMod (2 ^ (n + 1)) → ZMod (2 ^ (n + 1))), (∀ s, G (F s) = s) → (∀ s, F (s + 2 ^ n) = F s + 2 ^ n) →
      (∀ t b : ℕ, b < 2 →
        F ((t + b * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) =
          (((F (t : ZMod (2 ^ (n + 1)))).val % 2 ^ n + ((b + (F (t : ZMod (2 ^ (n + 1)))).val / 2 ^ n) % 2) * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) ∧
      (∀ t : ℕ, t < 2 ^ n →
        (G (((F (t : ZMod (2 ^ (n + 1)))).val % 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))).val / 2 ^ n = (F (t : ZMod (2 ^ (n + 1)))).val / 2 ^ n ∧ (G (((F (t : ZMod (2 ^ (n + 1)))).val % 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))).val % 2 ^ n = t) := fun n F G hGF hF =>
  ⟨fun t b hb => rot_rule n F hF t b hb, fun t ht => reverse_bit n F G hGF hF t ht⟩
