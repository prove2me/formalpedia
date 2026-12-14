-- Prove2me | solution 1 for ReadTwiceCount.descriptor_deriv
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:55.71527+00:00
-- url     : https://prove2.me/submissions/a3e28d67-db75-4c0a-9856-01c33680f7d0

import Mathlib
import Definitions.hex_9d.hex_9d.Def_ReadTwiceCount_Descriptor

open ReadTwiceCount

private lemma factor_bounds (l : Label) (x : ℝ) (hx : 1 ≤ x) :
    0 < l.factor x ∧ l.factor x < 1 := by
  have hx0 : 0 < x := by linarith
  cases l <;> simp only [Label.factor] <;>
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

private lemma factor_derivative (l : Label) (x : ℝ) (hx : 1 ≤ x) :
    HasDerivAt (fun z => l.factor z)
      (l.factor x * (if l = .NEQ then 1 / (x * (x + 1)) else -(1 / (x + 1)))) x := by
  have hx0 : 0 < x := by linarith
  have hx1 : x + 1 ≠ 0 := by positivity
  have h := (hasDerivAt_id' x).add_const 1
  cases l with
  | EQ =>
    simp only [Label.factor, reduceCtorEq, ↓reduceIte]
    convert! (hasDerivAt_const x (1 : ℝ)).fun_div h hx1 using 1
    field_simp
    ring
  | NEQ =>
    simp only [Label.factor, ↓reduceIte]
    convert! (hasDerivAt_id' x).fun_div h hx1 using 1
    field_simp
    ring

theorem solution (d : Descriptor) (hd : d.Nonsingular) (y : Fin d.n → ℝ)
    (hy : ∀ j, 1 ≤ y j) (i : Fin d.n) :
    HasDerivAt (fun z => d.value (Function.update y i z))
      (if d.label i = .NEQ then d.value y * (d.value y - 1) / (y i * (y i + 1))
        else -(d.value y * (d.value y - 1)) / (y i + 1)) (y i) := by
  -- The index i already witnesses that the descriptor has an input.
  have _ := hd
  let A := (1 / 2 : ℝ) ^ d.t * ∏ j ∈ Finset.univ.erase i, (d.label j).factor (y j)
  have hQ (z : ℝ) : d.Q (Function.update y i z) = A * (d.label i).factor z := by
    rw [Descriptor.Q, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self, mul_comm ((d.label i).factor z), ← mul_assoc]
    unfold A
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hQi : d.Q y = A * (d.label i).factor (y i) := by
    simpa only [Function.update_eq_self] using hQ (y i)
  have hA : A ≤ 1 := by
    apply mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num))
    · exact Finset.prod_nonneg fun j _ => (factor_bounds _ _ (hy j)).1.le
    · exact Finset.prod_le_one (fun j _ => (factor_bounds _ _ (hy j)).1.le)
        (fun j _ => (factor_bounds _ _ (hy j)).2.le)
  have hden : 1 - d.Q y ≠ 0 := by
    have hi := factor_bounds (d.label i) _ (hy i)
    rw [hQi]
    exact (sub_pos.mpr ((mul_le_of_le_one_left hi.1.le hA).trans_lt hi.2)).ne'
  let r := if d.label i = .NEQ then 1 / (y i * (y i + 1)) else -(1 / (y i + 1))
  have hQ' : HasDerivAt (fun z => d.Q (Function.update y i z)) (d.Q y * r) (y i) := by
    simp_rw [hQ, hQi, mul_assoc]
    exact (factor_derivative (d.label i) _ (hy i)).const_mul A
  have hv := (hasDerivAt_const (y i) (1 : ℝ)).fun_div (hQ'.const_sub 1)
    (by simpa only [Function.update_eq_self] using hden)
  simp only [Function.update_eq_self, zero_mul, one_mul, zero_sub, neg_neg] at hv
  have hid : d.value y * (d.value y - 1) = d.Q y / (1 - d.Q y) ^ 2 := by
    unfold Descriptor.value
    field_simp
    ring
  rw [hid]
  unfold Descriptor.value
  convert! hv using 1
  unfold r
  split <;> ring
