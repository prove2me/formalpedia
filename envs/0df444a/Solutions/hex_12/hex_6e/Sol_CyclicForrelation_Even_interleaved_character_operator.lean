-- Prove2me | solution 1 for CyclicForrelation.Even.interleaved_character_operator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:13:24.129663+00:00
-- url     : https://prove2.me/submissions/581677cd-99f4-434c-89e3-0d5c8091dad8

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift
import Theorems.hex_10.hex_2c.Thm_CyclicForrelation_Even_hadamard_mul_self

namespace CyclicForrelation.Even.Aux_F1

open CyclicForrelation.Even

theorem finRange_map_eq_range {α : Type} (k : ℕ) (g : Fin k → α) (d : α) :
    (List.finRange k).map g =
      (List.range k).map (fun j => if h : j < k then g ⟨j, h⟩ else d) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left (fun j _ => ?_)
  simp [j.isLt]

theorem range_pair_prod {α : Type} [Monoid α] (g : ℕ → α) (m : ℕ) :
    ((List.range (2 * m)).map g).prod =
      ((List.range m).map (fun i => g (2 * i) * g (2 * i + 1))).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_append, List.prod_append, ih]
    simp [mul_assoc]


theorem conj_list_prod {α : Type} [Monoid α] (H : α) (hH : H * H = 1) (l : List α) :
    (l.map (fun X => H * X * H)).prod = H * l.prod * H := by
  induction l with
  | nil => simp [hH]
  | cons X l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
    calc H * X * H * (H * l.prod * H) = H * X * (H * H) * l.prod * H := by
          simp only [mul_assoc]
      _ = H * (X * l.prod) * H := by rw [hH]; simp only [mul_one, mul_assoc]

theorem signValue_xor (a b : Bool) : signValue (Bool.xor a b) = signValue a * signValue b := by
  cases a <;> cases b <;> norm_num [signValue]

theorem decide_add (u v : ZMod 2) :
    decide (u + v = 1) = Bool.xor (decide (u = 1)) (decide (v = 1)) := by
  revert u v; decide

theorem binaryDot_comm {n : ℕ} (x y : Cube n) : binaryDot x y = binaryDot y x := by
  unfold binaryDot; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem binaryDot_add {n : ℕ} (x y a : Cube n) :
    binaryDot x (y + a) = binaryDot x y + binaryDot x a := by
  unfold binaryDot; simp [mul_add, Finset.sum_add_distrib]

theorem char_hadamard {n : ℕ} (a : Cube n) :
    phaseOracle (characterBit a) * hadamard n =
      hadamard n * Matrix.of (fun x y : Cube n => if x = y + a then (1 : ℝ) else 0) := by
  ext x y
  rw [phaseOracle, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  unfold hadamard character characterBit
  rw [← mul_div_assoc, ← signValue_xor, ← decide_add, binaryDot_add, binaryDot_comm a x,
    add_comm (binaryDot x a)]

end CyclicForrelation.Even.Aux_F1

open CyclicForrelation.Even CyclicForrelation.Even.Aux_F1

theorem solution (n m : ℕ) (f : OracleTuple n (2 * m))
    (a : Fin m → Cube n)
    (ha : ∀ i : Fin m, f ⟨2 * i.val, by have := i.isLt; omega⟩ = characterBit (a i)) :
    cyclicOperator f = hadamard n *
      ((List.finRange m).map (fun i : Fin m =>
        (Matrix.of fun x y : Cube n => if x = y + a i then (1 : ℝ) else 0) *
          phaseOracle (f ⟨2 * i.val + 1, by have := i.isLt; omega⟩))).prod * hadamard n := by
  unfold cyclicOperator
  rw [finRange_map_eq_range (2 * m) _ 1, range_pair_prod, finRange_map_eq_range m _ 1,
    ← conj_list_prod (hadamard n) (hadamard_mul_self n), List.map_map]
  congr 1
  refine List.map_congr_left (fun i hi => ?_)
  have hi' : i < m := List.mem_range.1 hi
  simp only [Function.comp_apply, dif_pos hi', dif_pos (show 2 * i < 2 * m by omega),
    dif_pos (show 2 * i + 1 < 2 * m by omega)]
  have h := ha ⟨i, hi'⟩
  simp only at h
  rw [h, ← mul_assoc, char_hadamard]
  simp only [mul_assoc]
