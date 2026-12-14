-- Prove2me | solution 1 for IRLSM.RIP.block_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:05.318097+00:00
-- url     : https://prove2.me/submissions/836bd75c-7280-4278-a7db-7690393c750b

import Mathlib
import Definitions.hex_74.hex_04.Def_IRLSM_Convergence_Basic

open HighDimStat.MatrixRank Matrix

private lemma rank_of_initial_rows {n p k : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (hz : ∀ (i : Fin n) (j : Fin p), ¬ (i : ℕ) < k → A i j = 0) : A.rank ≤ k := by
  let s := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)
  have hs : s.card ≤ k := Fin.card_filter_val_lt.trans_le (min_le_right n k)
  refine (A.rank_le_card_of_support_subset s ?_).trans hs
  rw [Function.support_subset_iff']
  intro i hi
  have h : ¬ (i : ℕ) < k := fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
  exact funext fun j => hz i j h

private lemma rank_of_zero_corner {n p k : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (hz : ∀ (i : Fin n) (j : Fin p), ¬ (i : ℕ) < k → ¬ (j : ℕ) < k → A i j = 0) :
    A.rank ≤ 2 * k := by
  let R := Matrix.of fun (i : Fin n) (j : Fin p) => if (i : ℕ) < k then A i j else 0
  let S := Matrix.of fun (i : Fin n) (j : Fin p) => if (i : ℕ) < k then 0 else A i j
  have hR : R.rank ≤ k := by
    apply rank_of_initial_rows
    intro i j hi
    simp [R, hi]
  have hS : S.rank ≤ k := by
    rw [← Matrix.rank_transpose]
    apply rank_of_initial_rows
    intro j i hj
    by_cases hi : (i : ℕ) < k
    · simp [S, hi]
    · simp [S, hi, hz i j hi hj]
  have hA : A = R + S := by
    ext i j
    by_cases hi : (i : ℕ) < k <;> simp [R, S, hi]
  rw [hA, two_mul]
  refine le_trans ?_ (Nat.add_le_add hR hS)
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma rotated_product {n p : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (hV : Vᵀ * V = 1) :
    U * A * Vᵀ * (V * B * Uᵀ) = U * (A * B) * Uᵀ := by
  rw [Matrix.mul_assoc V, ← Matrix.mul_assoc _ V, Matrix.mul_assoc _ Vᵀ V, hV, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem solution {n p : ℕ} (k : ℕ) (X X₁ : Matrix (Fin n) (Fin p) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin n) (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hD : ∀ (i : Fin n) (j : Fin p), ¬ ((i : ℕ) < k ∧ (j : ℕ) < k) → D i j = 0)
    (hX₁ : X₁ = U * D * Vᵀ) :
    let Hh : Matrix (Fin n) (Fin p) ℝ := Uᵀ * X * V
    let H0 : Matrix (Fin n) (Fin p) ℝ :=
      U * Matrix.of (fun (i : Fin n) (j : Fin p) =>
        if (i : ℕ) < k ∨ (j : ℕ) < k then Hh i j else 0) * Vᵀ
    let Hc : Matrix (Fin n) (Fin p) ℝ :=
      U * Matrix.of (fun (i : Fin n) (j : Fin p) =>
        if (i : ℕ) < k ∨ (j : ℕ) < k then 0 else Hh i j) * Vᵀ
    X = H0 + Hc ∧ H0.rank ≤ 2 * k ∧ X₁ * Hcᵀ = 0 ∧ X₁ᵀ * Hc = 0 ∧ traceInner H0 Hc = 0 := by
  intro Hh H0 Hc
  let A := Matrix.of fun (i : Fin n) (j : Fin p) =>
    if (i : ℕ) < k ∨ (j : ℕ) < k then Hh i j else 0
  let C := Matrix.of fun (i : Fin n) (j : Fin p) =>
    if (i : ℕ) < k ∨ (j : ℕ) < k then 0 else Hh i j
  have hAC : A + C = Hh := by
    ext i j
    by_cases h : (i : ℕ) < k ∨ (j : ℕ) < k <;> simp [A, C, h]
  have hDC : D * Cᵀ = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : (l : ℕ) < k
    · simp [C, hl]
    · rw [hD i l (fun h => hl h.2), zero_mul]
  have hDC' : Dᵀ * C = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : (l : ℕ) < k
    · simp [C, hl]
    · rw [Matrix.transpose_apply, hD l i (fun h => hl h.1), zero_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change X = U * A * Vᵀ + U * C * Vᵀ
    have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
    have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
    rw [← Matrix.add_mul, ← Matrix.mul_add, hAC]
    unfold Hh
    rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hU', Matrix.one_mul,
      Matrix.mul_assoc, hV', Matrix.mul_one]
  · change (U * A * Vᵀ).rank ≤ 2 * k
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    apply rank_of_zero_corner
    intro i j hi hj
    simp [A, hi, hj]
  · change X₁ * (U * C * Vᵀ)ᵀ = 0
    rw [hX₁, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      ← Matrix.mul_assoc V, rotated_product U V D Cᵀ hV, hDC, Matrix.mul_zero, Matrix.zero_mul]
  · change X₁ᵀ * (U * C * Vᵀ) = 0
    rw [hX₁, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      ← Matrix.mul_assoc V, rotated_product V U Dᵀ C hU, hDC', Matrix.mul_zero, Matrix.zero_mul]
  · change Matrix.trace (U * A * Vᵀ * (U * C * Vᵀ)ᵀ) = 0
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      ← Matrix.mul_assoc V, rotated_product U V A Cᵀ hV, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    change (∑ i, ∑ j, A i j * C i j) = 0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : (i : ℕ) < k ∨ (j : ℕ) < k <;> simp [A, C, h]
