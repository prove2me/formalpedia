-- Prove2me | solution 1 for FoundationsML.MultiClass.schatten_norm_ge_max_column_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:32.774849+00:00
-- url     : https://prove2.me/submissions/6f1658b0-7a65-4588-9a2f-1376296045a2

import Mathlib
open Finset Matrix

namespace SCHAux

lemma diag_le {c : ℕ} (A : Matrix (Fin c) (Fin c) ℝ) (hA : A.IsHermitian) (j : Fin c) (M : ℝ)
    (hM : ∀ k, hA.eigenvalues k ≤ M) : A j j ≤ M := by
  have hs := hA.spectral_theorem
  set U : Matrix (Fin c) (Fin c) ℝ := (hA.eigenvectorUnitary : Matrix (Fin c) (Fin c) ℝ) with hUdef
  have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hjj : A j j = ∑ k, hA.eigenvalues k * U j k ^ 2 := by
    conv_lhs => rw [hs]
    simp [mul_apply, diagonal, sq, hUdef]
    exact sum_congr rfl fun k _ => by ring
  have h1 : ∑ k, U j k ^ 2 = 1 := by
    have := congrFun (congrFun hU j) j
    simpa [mul_apply, sq] using this
  calc A j j = ∑ k, hA.eigenvalues k * U j k ^ 2 := hjj
    _ ≤ ∑ k, M * U j k ^ 2 :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hM k) (sq_nonneg _)
    _ = M := by rw [← mul_sum, h1, mul_one]

lemma eig_nonneg {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) (k : Fin c) :
    0 ≤ (isHermitian_conjTranspose_mul_self W).eigenvalues k :=
  (posSemidef_conjTranspose_mul_self W).eigenvalues_nonneg k

lemma col_sq {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) (j : Fin c) :
    (Wᴴ * W) j j = ∑ r, W r j ^ 2 := by
  simp [mul_apply, sq]

end SCHAux

open SCHAux

theorem solution {d c : ℕ} (p : ℝ) (hp : 1 ≤ p) (W : Matrix (Fin d) (Fin c) ℝ) :
    let sch : ℝ := (∑ k, (isHermitian_conjTranspose_mul_self W).eigenvalues k ^ (p / 2)) ^ (1 / p)
    (∀ j : Fin c, Real.sqrt (∑ r, W r j ^ 2) ≤ sch) ∧
    (∀ Λ : ℝ, sch ≤ Λ → ∀ (j : Fin c) (x : Fin d → ℝ),
      |∑ r, W r j * x r| ≤ Λ * Real.sqrt (∑ r, x r ^ 2)) := by
  intro sch
  set hA := isHermitian_conjTranspose_mul_self W
  set l := hA.eigenvalues with hl
  have hl0 : ∀ k, 0 ≤ l k := eig_nonneg W
  have hp0 : 0 < p := by linarith
  have h1 : ∀ j : Fin c, Real.sqrt (∑ r, W r j ^ 2) ≤ sch := by
    intro j
    obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image univ l ⟨j, mem_univ j⟩
    have hd := diag_le _ hA j (l k0) (fun k => hk0 k (mem_univ k))
    rw [col_sq] at hd
    have hB0 : 0 ≤ ∑ k, l k ^ (p / 2) := sum_nonneg fun k _ => Real.rpow_nonneg (hl0 k) _
    calc Real.sqrt (∑ r, W r j ^ 2) ≤ Real.sqrt (l k0) := Real.sqrt_le_sqrt hd
      _ = (l k0 ^ (p / 2)) ^ (1 / p) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hl0 k0)]; congr 1; field_simp
      _ ≤ sch := by
          apply Real.rpow_le_rpow (Real.rpow_nonneg (hl0 k0) _) _ (by positivity)
          exact single_le_sum (f := fun k => l k ^ (p / 2))
            (fun k _ => Real.rpow_nonneg (hl0 k) _) (mem_univ k0)
  refine ⟨h1, fun Λ hΛ j x => ?_⟩
  have hcs : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * ∑ r, W r j * x r ≤ Real.sqrt (∑ r, W r j ^ 2) * Real.sqrt (∑ r, x r ^ 2) := by
    intro s hs
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun r => s * W r j) x
    have e : ∀ r, (s * W r j) ^ 2 = W r j ^ 2 := fun r => by
      rcases hs with rfl | rfl <;> ring
    simp only [e] at h
    rw [mul_sum]; simpa [mul_assoc] using h
  have hX : 0 ≤ Real.sqrt (∑ r, x r ^ 2) := Real.sqrt_nonneg _
  have hle : Real.sqrt (∑ r, W r j ^ 2) * Real.sqrt (∑ r, x r ^ 2) ≤ Λ * Real.sqrt (∑ r, x r ^ 2) :=
    mul_le_mul_of_nonneg_right ((h1 j).trans hΛ) hX
  rw [abs_le]; constructor
  · have := hcs (-1) (Or.inr rfl); linarith
  · have := hcs 1 (Or.inl rfl); linarith
