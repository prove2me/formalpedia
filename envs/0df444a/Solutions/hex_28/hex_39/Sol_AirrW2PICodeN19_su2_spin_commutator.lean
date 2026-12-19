-- Prove2me | solution 1 for AirrW2PICodeN19.su2_spin_commutator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:28.461656+00:00
-- url     : https://prove2.me/submissions/5c7e55b3-ff76-4e07-8da1-fee7d2229c5a

import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Definitions.hex_38.hex_c3.Def_AirrW2PICodeN19

open Finset
open AirrW2PICodeN19

theorem solution (n : ℕ) (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    spinPlus n (spinMinus n v) k - spinMinus n (spinPlus n v) k = 2 * spinZ n v k := by
  unfold spinPlus spinMinus spinZ
  have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hterm1 : (if h : k.val + 1 < n + 1 then
      ((Real.sqrt (((k.val + 1) * (n - k.val) : ℕ) : ℝ) : ℝ) : ℂ) *
        (if h' : 0 < k.val + 1 then
          ((Real.sqrt (((k.val + 1) * (n + 1 - (k.val + 1)) : ℕ) : ℝ) : ℝ) : ℂ) *
            v ⟨k.val + 1 - 1, by omega⟩
        else 0)
    else 0) = ((((k.val + 1) * (n - k.val) : ℕ) : ℝ) : ℂ) * v k := by
    by_cases h1 : k.val + 1 < n + 1
    · have h1pos : 0 < k.val + 1 := Nat.succ_pos _
      simp only [h1, h1pos, ↓reduceDIte]
      have heq : (⟨k.val + 1 - 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp only; omega)
      have hn1 : n + 1 - (k.val + 1) = n - k.val := by omega
      rw [heq, hn1, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · have hk_eq : k.val = n := by omega
      simp [hk_eq]
  have hterm2 : (if h : 0 < k.val then
      ((Real.sqrt ((k.val * (n + 1 - k.val) : ℕ) : ℝ) : ℝ) : ℂ) *
        (if h' : k.val - 1 + 1 < n + 1 then
          ((Real.sqrt (((k.val - 1 + 1) * (n - (k.val - 1)) : ℕ) : ℝ) : ℝ) : ℂ) *
            v ⟨k.val - 1 + 1, h'⟩
        else 0)
    else 0) = (((k.val * (n + 1 - k.val) : ℕ) : ℝ) : ℂ) * v k := by
    by_cases h2 : 0 < k.val
    · have h2lt : k.val - 1 + 1 < n + 1 := by omega
      simp only [h2, h2lt, ↓reduceDIte]
      have heq : (⟨k.val - 1 + 1, h2lt⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp only; omega)
      have hn2 : k.val - 1 + 1 = k.val := by omega
      have hn3 : n - (k.val - 1) = n + 1 - k.val := by omega
      rw [heq, hn2, hn3, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · have hk0 : k.val = 0 := by omega
      simp [hk0]
  dsimp only
  rw [hterm1, hterm2, ← sub_mul, ← Complex.ofReal_sub]
  have hcast : (((k.val + 1) * (n - k.val) : ℕ) : ℝ) - ((k.val * (n + 1 - k.val) : ℕ) : ℝ) =
      2 * ((n : ℝ) / 2 - (k.val : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn,
        Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast, Complex.ofReal_mul]
  push_cast
  ring
