-- Prove2me | solution 1 for Han2026Stern.psi_hankel_three
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:13:46.282547+00:00
-- url     : https://prove2.me/submissions/481509a8-bee6-476b-9320-8cf8acd3565f

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

theorem stern_values :
    (List.range 18).map stern = [0, 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 5, 3, 4, 1, 5] := by
  decide

lemma inv_coeff_rec (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), stern (i + 1) * PowerSeries.coeff (k - i) (PowerSeries.invOfUnit G 1) =
      if k = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k) (PowerSeries.mul_invOfUnit G 1 (by
    simp [G]; rfl))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [G, PowerSeries.coeff_mk, PowerSeries.coeff_one] using h

theorem psi_values :
    (List.range 13).map psi = [1, -1, 0, 2, -2, -1, 3, -2, -1, 5, -4, -3, 7] := by
  set c : ℕ → ℤ := fun k => PowerSeries.coeff k (PowerSeries.invOfUnit G 1) with hc
  have hs := stern_values
  simp only [List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append,
    List.cons.injEq] at hs
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, -⟩ := hs
  have r : ∀ k, ∑ i ∈ Finset.range (k + 1), stern (i + 1) * c (k - i) = if k = 0 then 1 else 0 :=
    inv_coeff_rec
  have e0 := r 0; have e1 := r 1; have e2 := r 2; have e3 := r 3; have e4 := r 4
  have e5 := r 5; have e6 := r 6; have e7 := r 7; have e8 := r 8; have e9 := r 9
  have e10 := r 10; have e11 := r 11; have e12 := r 12; have e13 := r 13; have e14 := r 14
  have e15 := r 15
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, s1, s2, s3, s4, s5, s6, s7,
    s8, s9, s10, s11, s12, s13, s14, s15, s16, Nat.reduceAdd, Nat.reduceSub, Nat.sub_self,
    Nat.sub_zero, reduceCtorEq, if_false, if_true] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  have c0 : c 0 = 1 := by linarith
  have c1 : c 1 = -1 := by linarith
  have c2 : c 2 = -1 := by linarith
  have c3 : c 3 = 2 := by linarith
  have c4 : c 4 = -2 := by linarith
  have c5 : c 5 = 0 := by linarith
  have c6 : c 6 = 4 := by linarith
  have c7 : c 7 = -4 := by linarith
  have c8 : c 8 = -2 := by linarith
  have c9 : c 9 = 6 := by linarith
  have c10 : c 10 = -4 := by linarith
  have c11 : c 11 = -2 := by linarith
  have c12 : c 12 = 10 := by linarith
  have c13 : c 13 = -8 := by linarith
  have c14 : c 14 = -6 := by linarith
  have c15 : c 15 = 14 := by linarith
  simp only [psi, List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append]
  change [c 3 / 2, c 4 / 2, c 5 / 2, c 6 / 2, c 7 / 2, c 8 / 2, c 9 / 2, c 10 / 2, c 11 / 2,
    c 12 / 2, c 13 / 2, c 14 / 2, c 15 / 2] = _
  rw [c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
  rfl


theorem psi_hankel_three_arch : hankel psi 3 = -2 := by
  have h := psi_values
  simp only [List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append,
    List.cons.injEq] at h
  obtain ⟨p0, p1, p2, p3, p4, -⟩ := h
  rw [hankel, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, zero_add,
    add_zero, p0, p1, p2, p3, p4]
  norm_num


end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution : hankel psi 3 = -2 := by
  apply Han2026Stern.psi_hankel_three_arch <;> assumption
