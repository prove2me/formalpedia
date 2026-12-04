-- Prove2me | solution 1 for QCopyMono.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:39:54.715233+00:00
-- url     : https://prove2.me/submissions/64f06ba7-edcf-4192-82fc-0bcfa4f80bec

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_18.hex_d0.Def_QCopyMono_Influence

open QAlgorithms
open QCopyMono (sgn influence)

namespace QCopyMonoEq4

lemma flip_flip {n : ℕ} (x : Qubits n) (i : Fin n) : QCopyMono.flip (QCopyMono.flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [QCopyMono.flip]
  · simp [QCopyMono.flip, Function.update_of_ne h]

lemma flip_self {n : ℕ} (x : Qubits n) (i : Fin n) : QCopyMono.flip x i i = !x i := by
  simp [QCopyMono.flip]

lemma flip_ne {n : ℕ} (x : Qubits n) {i j : Fin n} (h : j ≠ i) : QCopyMono.flip x i j = x j := by
  simp [QCopyMono.flip, Function.update_of_ne h]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- Flipping coordinate `i` is an involution of the cube. -/
def flipPerm {n : ℕ} (i : Fin n) : Equiv.Perm (Qubits n) :=
  Function.Involutive.toPerm (fun x => QCopyMono.flip x i) (fun x => flip_flip x i)

lemma sum_flip {n : ℕ} (i : Fin n) (g : Qubits n → ℝ) :
    ∑ x, g (QCopyMono.flip x i) = ∑ x, g x :=
  Equiv.sum_comp (flipPerm i) g

lemma le_flip {n : ℕ} (x : Qubits n) (i : Fin n) (h : x i = false) : x ≤ QCopyMono.flip x i := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [flip_self, h]
  · simp [flip_ne x hj]

lemma flip_le {n : ℕ} (x : Qubits n) (i : Fin n) (h : x i = true) : QCopyMono.flip x i ≤ x := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [flip_self, h]
  · simp [flip_ne x hj]

lemma ind_eq {n : ℕ} (f : Qubits n → Bool) (hf : Monotone f) (x : Qubits n) (i : Fin n) :
    (if f x ≠ f (QCopyMono.flip x i) then (1 : ℝ) else 0) =
      (sgn (f x) - sgn (f (QCopyMono.flip x i))) * sgn (x i) / 2 := by
  cases hx : x i
  · have h := hf (le_flip x i hx)
    revert h
    cases f x <;> cases f (QCopyMono.flip x i) <;> norm_num [sgn]
  · have h := hf (flip_le x i hx)
    revert h
    cases f x <;> cases f (QCopyMono.flip x i) <;> norm_num [sgn]

lemma card_eq {n : ℕ} (f : Qubits n → Bool) (hf : Monotone f) (i : Fin n) :
    ((Finset.univ.filter fun x => f x ≠ f (QCopyMono.flip x i)).card : ℝ) =
      ∑ x, sgn (f x) * sgn (x i) := by
  rw [Finset.natCast_card_filter]
  simp_rw [ind_eq f hf]
  have h2 : ∑ x : Qubits n, sgn (f (QCopyMono.flip x i)) * sgn (x i) =
      -∑ x : Qubits n, sgn (f x) * sgn (x i) := by
    have h := sum_flip i (fun x => sgn (f (QCopyMono.flip x i)) * sgn (x i))
    simp only [flip_flip, flip_self, sgn_not, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  rw [← Finset.sum_div]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, h2]
  ring

lemma sum_sgn_mul {n : ℕ} (i j : Fin n) :
    ∑ x : Qubits n, sgn (x i) * sgn (x j) = if i = j then 2 ^ n else 0 := by
  split_ifs with h
  · subst h; simp [sgn_sq]
  · have h1 := sum_flip i (fun x => sgn (x i) * sgn (x j))
    simp only [flip_self, sgn_not, flip_ne _ (Ne.symm h)] at h1
    simp only [neg_mul, Finset.sum_neg_distrib] at h1
    linarith

lemma sum_sq {n : ℕ} :
    ∑ x : Qubits n, (∑ i, sgn (x i)) ^ 2 = n * 2 ^ n := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Qubits n)]
  simp [sum_sgn_mul]

end QCopyMonoEq4

open QCopyMonoEq4 in
theorem solution (n : ℕ) (f : Qubits n → Bool) (hf : Monotone f) :
    QCopyMono.influence f ≤ Real.sqrt n := by
  have hI : QCopyMono.influence f =
      (∑ x : Qubits n, sgn (f x) * ∑ i, sgn (x i)) / 2 ^ n := by
    unfold QCopyMono.influence
    simp_rw [card_eq f hf, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : Qubits n => sgn (f x))
    (fun x => ∑ i, sgn (x i))
  simp only [sq (sgn _), sgn_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_sq] at hcs
  have hc : (Fintype.card (Qubits n) : ℝ) = 2 ^ n := by simp
  rw [hc] at hcs
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [hI, div_le_iff₀ hp]
  have : Real.sqrt ((2 ^ n) ^ 2 * n) = 2 ^ n * Real.sqrt n := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]
  calc _ ≤ |∑ x : Qubits n, sgn (f x) * ∑ i, sgn (x i)| := le_abs_self _
    _ ≤ Real.sqrt ((2 ^ n) ^ 2 * n) := Real.abs_le_sqrt (by nlinarith)
    _ = _ := by rw [this]; ring
