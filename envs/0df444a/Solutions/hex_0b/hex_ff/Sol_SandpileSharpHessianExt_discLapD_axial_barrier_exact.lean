-- Prove2me | solution 1 for SandpileSharpHessianExt.discLapD_axial_barrier_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:34:16.450574+00:00
-- url     : https://prove2.me/submissions/b9a68059-eaaf-4d73-9706-606114b44eea

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem sumFin_eq (n : Nat) (f : Fin n → Int) : sumFin n f = ∑ k, f k := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Fin.sum_univ_castSucc]
    rfl

theorem tri_two (k : Nat) : 2 * (tri k : Int) = k * (k + 1) := by
  induction k with
  | zero => simp [tri]
  | succ k ih => simp only [tri]; push_cast; nlinarith [ih]

theorem triInt_two (m : Int) : 2 * triInt m = m * (m - 1) := by
  rcases m with (_ | k) | k
  · simp [triInt]
  · simp only [triInt]
    have := tri_two k
    have e : (Int.ofNat (k+1)) = (k:Int) + 1 := by simp
    rw [e]; push_cast at *
    nlinarith [this]
  · simp only [triInt]
    have := tri_two (k+1)
    have e : Int.negSucc k = -((k:Int) + 1) := by simp [Int.negSucc_eq]
    rw [e]; push_cast at *
    nlinarith [this]

theorem triInt_succ (m : Int) : triInt (m + 1) + triInt (m - 1) - 2 * triInt m = 1 := by
  have a := triInt_two (m+1)
  have b := triInt_two (m-1)
  have c := triInt_two m
  nlinarith [a, b, c]

theorem solution
    {d : Nat} (i0 : Fin d) (h R : Int) (x : Fin d → Int) :
    let c_h : Int := 2 * (d : Int) - 1 - h
    let V : (Fin d → Int) → Int := fun y => c_h * triInt (y i0 - R)
    discLapD V x = c_h := by
  intro c_h V
  have key : ∀ k : Fin d, (V (addBasis x k 1) + V (addBasis x k (-1)) - 2 * V x)
      = if k = i0 then c_h else 0 := by
    intro k
    by_cases hk : k = i0
    · subst hk
      simp only [V, addBasis, if_true]
      have := triInt_succ (x k - R)
      have e1 : x k + 1 - R = (x k - R) + 1 := by ring
      have e2 : x k + -1 - R = (x k - R) - 1 := by ring
      rw [e1, e2]
      linear_combination c_h * this
    · have hk' : i0 ≠ k := Ne.symm hk
      simp [V, addBasis, hk', hk]; ring
  have h2 : discLapD V x = ∑ k : Fin d, (V (addBasis x k 1) + V (addBasis x k (-1)) - 2 * V x) := by
    simp only [discLapD, neighborSum, sumFin_eq]
    rw [Finset.sum_sub_distrib]; simp; ring
  rw [h2, Finset.sum_congr rfl (fun k _ => key k)]
  simp
