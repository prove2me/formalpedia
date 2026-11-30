-- Prove2me | solution 1 for PvsNP.walsh_tail_correlation_sq_ge
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:48:07.64759+00:00
-- url     : https://prove2.me/submissions/165e5930-f986-4c5b-9637-ce936eb39973

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace PvsNP.WalshTailCorrelation

variable {Coordinate : Type} [Fintype Coordinate]

private def factor (modeBit pointBit : Bool) : ℚ :=
  if modeBit && pointBit then -1 else 1

/-- The Walsh character with the given Boolean mode. -/
def character (mode point : Coordinate → Bool) : ℚ :=
  ∏ i, factor (mode i) (point i)

/-- The unnormalized Walsh correlation on a finite set of Boolean points. -/
def correlation (support : Finset (Coordinate → Bool))
    (signal : (Coordinate → Bool) → ℚ) (mode : Coordinate → Bool) : ℚ :=
  ∑ point ∈ support, signal point * character mode point

private def flipAt [DecidableEq Coordinate] (i : Coordinate)
    (mode : Coordinate → Bool) : Coordinate → Bool :=
  fun j => if j = i then !mode j else mode j

omit [Fintype Coordinate] in
private theorem flipAt_involutive [DecidableEq Coordinate] (i : Coordinate) :
    Function.Involutive (flipAt i) := by
  intro mode
  funext j
  by_cases h : j = i <;> simp [flipAt, h]

private theorem character_mul_self (mode point : Coordinate → Bool) :
    character mode point * character mode point = 1 := by
  rw [character, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by
    cases mode i <;> cases point i <;> norm_num [factor]

private theorem character_mul_flip [DecidableEq Coordinate]
    (i : Coordinate) (mode x y : Coordinate → Bool) (hxy : x i ≠ y i) :
    character (flipAt i mode) x * character (flipAt i mode) y =
      -(character mode x * character mode y) := by
  let a := fun j => factor (flipAt i mode j) (x j) * factor (flipAt i mode j) (y j)
  let b := fun j => factor (mode j) (x j) * factor (mode j) (y j)
  have hAt : a i = -b i := by
    cases hm : mode i <;> cases hx : x i <;> cases hy : y i <;>
      simp_all [a, b, flipAt, factor]
  have hAway : (∏ j ∈ Finset.univ.erase i, a j) = ∏ j ∈ Finset.univ.erase i, b j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [a, b, flipAt, (Finset.mem_erase.mp hj).1]
  simp only [character, ← Finset.prod_mul_distrib]
  change (∏ j, a j) = -(∏ j, b j)
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), hAt, hAway, neg_mul]

variable [DecidableEq Coordinate]

/-- Distinct Boolean points give orthogonal columns of the Walsh matrix. -/
theorem sum_character_mul (x y : Coordinate → Bool) :
    (∑ mode, character mode x * character mode y) =
      if x = y then (Fintype.card (Coordinate → Bool) : ℚ) else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [character_mul_self]
  · have hi : ∃ i, x i ≠ y i := by
      by_contra! hpoint
      exact h (funext hpoint)
    obtain ⟨i, hi⟩ := hi
    let flip : (Coordinate → Bool) ≃ (Coordinate → Bool) :=
      { toFun := flipAt i
        invFun := flipAt i
        left_inv := flipAt_involutive i
        right_inv := flipAt_involutive i }
    have hsum := Equiv.sum_comp flip (fun mode => character mode x * character mode y)
    change (∑ mode, character (flipAt i mode) x * character (flipAt i mode) y) = _ at hsum
    simp only [character_mul_flip i _ x y hi, Finset.sum_neg_distrib] at hsum
    simp only [if_neg h]
    linarith

/-- Parseval for a signal extended by zero outside its finite support. -/
theorem sum_correlation_sq (support : Finset (Coordinate → Bool))
    (signal : (Coordinate → Bool) → ℚ) :
    (∑ mode, correlation support signal mode ^ 2) =
      (Fintype.card (Coordinate → Bool) : ℚ) * (∑ x ∈ support, signal x ^ 2) := by
  classical
  have expand (mode : Coordinate → Bool) :
      correlation support signal mode ^ 2 =
        ∑ x ∈ support, ∑ y ∈ support,
          (signal x * signal y) * (character mode x * character mode y) := by
    rw [correlation, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  calc
    _ = ∑ x ∈ support, ∑ y ∈ support,
          (signal x * signal y) * (∑ mode, character mode x * character mode y) := by
      simp_rw [expand]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [sum_character_mul, mul_ite, mul_zero, Finset.sum_ite_eq, if_pos hx]
      ring

/-- Some Walsh mode has squared correlation at least the signal's squared mass. -/
theorem exists_correlation_sq_ge (support : Finset (Coordinate → Bool))
    (signal : (Coordinate → Bool) → ℚ) :
    ∃ mode : Coordinate → Bool, (∑ x ∈ support, signal x ^ 2) ≤
      correlation support signal mode ^ 2 := by
  classical
  by_contra! h
  have hlt : (∑ mode, correlation support signal mode ^ 2) <
      ∑ _mode : Coordinate → Bool, ∑ x ∈ support, signal x ^ 2 :=
    Finset.sum_lt_sum (fun mode _ => (h mode).le)
      ⟨fun _ => false, Finset.mem_univ _, h (fun _ => false)⟩
  rw [sum_correlation_sq] at hlt
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  exact (lt_irrefl _) hlt

end PvsNP.WalshTailCorrelation

theorem solution {Coordinate : Type} [Fintype Coordinate]
    [DecidableEq Coordinate] (support : Finset (Coordinate → Bool))
    (signal : (Coordinate → Bool) → ℚ) :
    ∃ mode : Coordinate → Bool, (∑ x ∈ support, signal x ^ 2) ≤
      (∑ point ∈ support, signal point *
        (∏ i, (if mode i && point i then -1 else 1 : ℚ))) ^ 2 := by
  exact PvsNP.WalshTailCorrelation.exists_correlation_sq_ge support signal
