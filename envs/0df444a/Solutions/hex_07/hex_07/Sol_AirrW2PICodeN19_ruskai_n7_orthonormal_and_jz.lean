-- Prove2me | solution 1 for AirrW2PICodeN19.ruskai_n7_orthonormal_and_jz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:29.519805+00:00
-- url     : https://prove2.me/submissions/da2e4bd2-e02f-4ec6-be8c-e36cc1148d8e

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

theorem solution :
    dickeInner ruskai0 ruskai0 = 1 ∧
    dickeInner ruskai1 ruskai1 = 1 ∧
    dickeInner ruskai0 ruskai1 = 0 ∧
    dickeInner ruskai0 (spinZ 7 ruskai0) = 0 ∧
    dickeInner ruskai1 (spinZ 7 ruskai1) = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have h10ne : Real.sqrt 10 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold dickeInner
    rw [Fin.sum_univ_eight]
    simp only [ruskai0, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl, ↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, map_zero, mul_zero, zero_mul, add_zero, zero_add, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    norm_cast
    field_simp
    nlinarith
  · unfold dickeInner
    rw [Fin.sum_univ_eight]
    simp only [ruskai1, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl, ↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, map_zero, mul_zero, zero_mul, add_zero, zero_add, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    norm_cast
    field_simp
    nlinarith
  · unfold dickeInner
    rw [Fin.sum_univ_eight]
    simp only [ruskai0, ruskai1, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl, ↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, map_zero, mul_zero, zero_mul, add_zero, zero_add]
  · unfold dickeInner spinZ
    rw [Fin.sum_univ_eight]
    simp only [ruskai0, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl, ↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, map_zero, mul_zero, zero_mul, add_zero, zero_add, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_add]
    norm_cast
    field_simp
    nlinarith
  · unfold dickeInner spinZ
    rw [Fin.sum_univ_eight]
    simp only [ruskai1, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl, ↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff, map_zero, mul_zero, zero_mul, add_zero, zero_add, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_add]
    norm_cast
    field_simp
    nlinarith
