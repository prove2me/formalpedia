-- Prove2me | solution 1 for gauss_quadrature_moments
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:08:35.849964+00:00
-- url     : https://prove2.me/submissions/2f2147ba-67e8-447b-9d45-38f826e28ecf

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Matrix

private noncomputable def jacobiMat (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 then Real.sqrt (j.val : ℝ)
    else if i.val = j.val + 1 then Real.sqrt (i.val : ℝ)
    else 0

private lemma jacobiMat_isHermitian (k : ℕ) : (jacobiMat k).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, jacobiMat, of_apply]
  split_ifs <;> first | rfl | omega

private noncomputable def Fval (r j : ℕ) : ℝ :=
  if j ≤ r ∧ (r - j) % 2 = 0 then
    (r.factorial : ℝ) / ((((r - j) / 2).factorial : ℝ) * (2 : ℝ) ^ ((r - j) / 2))
  else 0

private lemma Fval_recurrence (r j : ℕ) :
    Fval (r + 1) j = (if j = 0 then 0 else (j : ℝ) * Fval r (j - 1)) + Fval r (j + 1) := by
  unfold Fval
  by_cases h : j ≤ r + 1 ∧ (r + 1 - j) % 2 = 0
  · rw [if_pos h]
    rcases h with ⟨hle, hmod⟩
    set t := (r + 1 - j) / 2 with ht_def
    have ht_eq : 2 * t = r + 1 - j := by omega
    have hterm1 : (if j = 0 then 0 else (j : ℝ) *
        (if j - 1 ≤ r ∧ (r - (j - 1)) % 2 = 0 then
          (r.factorial : ℝ) / ((((r - (j - 1)) / 2).factorial : ℝ) * (2 : ℝ) ^ ((r - (j - 1)) / 2))
        else 0)) = (j : ℝ) * ((r.factorial : ℝ) / ((t.factorial : ℝ) * (2 : ℝ) ^ t)) := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [if_neg hj0]
        have h1 : j - 1 ≤ r ∧ (r - (j - 1)) % 2 = 0 := by omega
        rw [if_pos h1]
        have heq : (r - (j - 1)) / 2 = t := by omega
        rw [heq]
    have hterm2 : (if j + 1 ≤ r ∧ (r - (j + 1)) % 2 = 0 then
        (r.factorial : ℝ) / ((((r - (j + 1)) / 2).factorial : ℝ) * (2 : ℝ) ^ ((r - (j + 1)) / 2))
      else 0) = (2 * t : ℝ) * ((r.factorial : ℝ) / ((t.factorial : ℝ) * (2 : ℝ) ^ t)) := by
      by_cases ht0 : t = 0
      · have hnot : ¬ (j + 1 ≤ r ∧ (r - (j + 1)) % 2 = 0) := by omega
        rw [if_neg hnot, ht0]; simp
      · have h2 : j + 1 ≤ r ∧ (r - (j + 1)) % 2 = 0 := by omega
        rw [if_pos h2]
        have heq : (r - (j + 1)) / 2 = t - 1 := by omega
        rw [heq]
        obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        rw [hu]
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfu : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
        have hp2 : (2 : ℝ) ^ u ≠ 0 := pow_ne_zero u (by norm_num)
        have hu1 : ((u : ℝ) + 1) ≠ 0 := by positivity
        field_simp
    rw [hterm1, hterm2]
    have hjt : (j : ℝ) + (2 * t : ℝ) = (r + 1 : ℝ) := by
      have : j + 2 * t = r + 1 := by omega
      exact_mod_cast this
    rw [← add_mul, hjt, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg h]
    have h1 : (if j = 0 then 0 else (j : ℝ) *
        (if j - 1 ≤ r ∧ (r - (j - 1)) % 2 = 0 then
          (r.factorial : ℝ) / ((((r - (j - 1)) / 2).factorial : ℝ) * (2 : ℝ) ^ ((r - (j - 1)) / 2))
        else 0)) = 0 := by
      by_cases hj0 : j = 0
      · simp [hj0]
      · rw [if_neg hj0]
        have hnot : ¬ (j - 1 ≤ r ∧ (r - (j - 1)) % 2 = 0) := by omega
        rw [if_neg hnot, mul_zero]
    have h2 : (if j + 1 ≤ r ∧ (r - (j + 1)) % 2 = 0 then
        (r.factorial : ℝ) / ((((r - (j + 1)) / 2).factorial : ℝ) * (2 : ℝ) ^ ((r - (j + 1)) / 2))
      else 0) = 0 := by
      have hnot : ¬ (j + 1 ≤ r ∧ (r - (j + 1)) % 2 = 0) := by omega
      rw [if_neg hnot]
    rw [h1, h2, add_zero]

private lemma jacobi_pow_entry (k r : ℕ) :
    ∀ j : Fin (k + 1), r + j.val ≤ 2 * k →
      ((jacobiMat k) ^ r) j 0 = Fval r j.val / Real.sqrt (j.val.factorial : ℝ) := by
  induction r with
  | zero =>
    intro j _
    rw [pow_zero, Matrix.one_apply]
    by_cases hj : j = 0
    · subst hj
      simp [Fval]
    · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      rw [if_neg hj]
      unfold Fval
      have : ¬ (j.val ≤ 0 ∧ (0 - j.val) % 2 = 0) := by omega
      rw [if_neg this, zero_div]
  | succ r ih =>
    intro j hjle
    rw [pow_succ', Matrix.mul_apply]
    have hsum : ∑ l : Fin (k + 1), jacobiMat k j l * (jacobiMat k ^ r) l 0 =
        (if h1 : 0 < j.val then Real.sqrt (j.val : ℝ) * (jacobiMat k ^ r) ⟨j.val - 1, by omega⟩ 0 else 0) +
        (if h2 : j.val + 1 < k + 1 then Real.sqrt ((j.val + 1 : ℕ) : ℝ) * (jacobiMat k ^ r) ⟨j.val + 1, h2⟩ 0 else 0) := by
      have hsupp : ∀ l : Fin (k + 1), l.val ≠ j.val - 1 → l.val ≠ j.val + 1 →
          jacobiMat k j l * (jacobiMat k ^ r) l 0 = 0 := by
        intro l hne1 hne2
        simp only [jacobiMat, of_apply]
        have ha : ¬ (l.val = j.val + 1) := hne2
        have hb : ¬ (j.val = l.val + 1) := by omega
        rw [if_neg ha, if_neg hb, zero_mul]
      by_cases h1 : 0 < j.val <;> by_cases h2 : j.val + 1 < k + 1
      · let l1 : Fin (k + 1) := ⟨j.val - 1, by omega⟩
        let l2 : Fin (k + 1) := ⟨j.val + 1, h2⟩
        have hne : l1 ≠ l2 := by intro heq; have := congrArg Fin.val heq; dsimp [l1, l2] at this; omega
        rw [Finset.sum_eq_add l1 l2 hne]
        · rw [dif_pos h1, dif_pos h2]
          simp only [jacobiMat, of_apply, l1, l2]
          have ha1 : ¬ (j.val - 1 = j.val + 1) := by omega
          have hb1 : j.val = j.val - 1 + 1 := by omega
          rw [if_neg ha1, if_pos hb1, if_true]
        · intro l _ hl
          exact hsupp l (fun h => hl.1 (Fin.ext h)) (fun h => hl.2 (Fin.ext h))
        · intro h; exact absurd (Finset.mem_univ l1) h
        · intro h; exact absurd (Finset.mem_univ l2) h
      · let l1 : Fin (k + 1) := ⟨j.val - 1, by omega⟩
        rw [Finset.sum_eq_single l1]
        · rw [dif_pos h1, dif_neg h2, add_zero]
          simp only [jacobiMat, of_apply, l1]
          have ha1 : ¬ (j.val - 1 = j.val + 1) := by omega
          have hb1 : j.val = j.val - 1 + 1 := by omega
          rw [if_neg ha1, if_pos hb1]
        · intro l _ hl1
          exact hsupp l (fun h => hl1 (Fin.ext h)) (fun h => h2 (by omega))
        · intro h; exact absurd (Finset.mem_univ l1) h
      · let l2 : Fin (k + 1) := ⟨j.val + 1, h2⟩
        rw [Finset.sum_eq_single l2]
        · rw [dif_neg h1, dif_pos h2, zero_add]
          simp only [jacobiMat, of_apply, l2]
          rw [if_true]
        · intro l _ hl2
          have hj0 : j.val = 0 := by omega
          simp only [jacobiMat, of_apply]
          have ha : ¬ (l.val = j.val + 1) := fun h => hl2 (Fin.ext h)
          have hb : ¬ (j.val = l.val + 1) := by omega
          rw [if_neg ha, if_neg hb, zero_mul]
        · intro h; exact absurd (Finset.mem_univ l2) h
      · rw [dif_neg h1, dif_neg h2, add_zero]
        apply Finset.sum_eq_zero
        intro l _
        have hj0 : j.val = 0 := by omega
        simp only [jacobiMat, of_apply]
        have ha : ¬ (l.val = j.val + 1) := by omega
        have hb : ¬ (j.val = l.val + 1) := by omega
        rw [if_neg ha, if_neg hb, zero_mul]
    rw [hsum, Fval_recurrence r j.val]
    have hsqrt_pos : 0 < Real.sqrt (j.val.factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos j.val))
    have ht1 : (if h1 : 0 < j.val then Real.sqrt (j.val : ℝ) * (jacobiMat k ^ r) ⟨j.val - 1, by omega⟩ 0 else 0) =
        (if j.val = 0 then 0 else (j.val : ℝ) * Fval r (j.val - 1)) / Real.sqrt (j.val.factorial : ℝ) := by
      by_cases h1 : 0 < j.val
      · have hjne : j.val ≠ 0 := by omega
        rw [dif_pos h1, if_neg hjne]
        rw [ih ⟨j.val - 1, by omega⟩ (by dsimp; omega)]
        have hfac : (j.val.factorial : ℝ) = (j.val : ℝ) * ((j.val - 1).factorial : ℝ) := by
          have : j.val.factorial = j.val * (j.val - 1).factorial := (Nat.mul_factorial_pred hjne).symm
          exact_mod_cast this
        rw [hfac, Real.sqrt_mul (Nat.cast_nonneg j.val)]
        have hsj : 0 < Real.sqrt (j.val : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h1)
        have hsf : 0 < Real.sqrt ((j.val - 1).factorial : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
        field_simp
        rw [Real.sq_sqrt (Nat.cast_nonneg j.val)]; ring
      · have hj0 : j.val = 0 := by omega
        rw [dif_neg h1, if_pos hj0, zero_div]
    have ht2 : (if h2 : j.val + 1 < k + 1 then Real.sqrt ((j.val + 1 : ℕ) : ℝ) * (jacobiMat k ^ r) ⟨j.val + 1, h2⟩ 0 else 0) =
        Fval r (j.val + 1) / Real.sqrt (j.val.factorial : ℝ) := by
      by_cases h2 : j.val + 1 < k + 1
      · rw [dif_pos h2]
        rw [ih ⟨j.val + 1, h2⟩ (by dsimp; omega)]
        have hfac : ((j.val + 1).factorial : ℝ) = ((j.val + 1 : ℕ) : ℝ) * (j.val.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac, Real.sqrt_mul (Nat.cast_nonneg (j.val + 1))]
        have hsj : 0 < Real.sqrt ((j.val + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        field_simp
      · rw [dif_neg h2]
        have hjk : j.val = k := by omega
        have hrl : r < j.val + 1 := by omega
        unfold Fval
        have hnot : ¬ (j.val + 1 ≤ r ∧ (r - (j.val + 1)) % 2 = 0) := by omega
        rw [if_neg hnot, zero_div]
    rw [ht1, ht2, add_div]

theorem _root_.solution (k : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (w : S → ℝ) (a : S → ℝ), (∀ s, 0 ≤ w s) ∧
      ∀ m : ℕ, m ≤ k → ∑ s, w s * a s ^ (2 * m) = ((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * 2 ^ m) := by
  let A := jacobiMat k
  have hA : A.IsHermitian := jacobiMat_isHermitian k
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := (hA.eigenvectorUnitary : Matrix _ _ ℝ)
  let ev : Fin (k + 1) → ℝ := hA.eigenvalues
  refine ⟨Fin (k + 1), inferInstance, fun s => (U 0 s) ^ 2, ev, fun s => sq_nonneg _, ?_⟩
  intro m hm
  have hpow : ∀ r : ℕ, (A ^ r) 0 0 = ∑ s : Fin (k + 1), (U 0 s) ^ 2 * ev s ^ r := by
    intro r
    have hstar : star U = Uᵀ := conjTranspose_eq_transpose_of_trivial U
    have hU : A = U * Matrix.diagonal ev * Uᵀ := by
      have hspec := hA.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      simpa [U, ev, hstar] using hspec
    have hUUT : Uᵀ * U = 1 := by
      have := (hA.eigenvectorUnitary).2.1
      simpa [U, hstar] using this
    have hUUT2 : U * Uᵀ = 1 := by
      have := (hA.eigenvectorUnitary).2.2
      simpa [U, hstar] using this
    have hApow : A ^ r = U * Matrix.diagonal (fun s => ev s ^ r) * Uᵀ := by
      induction r with
      | zero =>
        simp [hUUT2]
      | succ r ihr =>
        rw [pow_succ, ihr, hU]
        calc
          U * diagonal (fun s => ev s ^ r) * Uᵀ * (U * diagonal ev * Uᵀ)
            = U * diagonal (fun s => ev s ^ r) * (Uᵀ * U) * diagonal ev * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * (diagonal (fun s => ev s ^ r) * diagonal ev) * Uᵀ := by
                rw [hUUT, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun s => ev s ^ (r + 1)) * Uᵀ := by
                rw [diagonal_mul_diagonal]; simp_rw [← pow_succ]
    rw [hApow, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  rw [← hpow (2 * m)]
  have h0 := jacobi_pow_entry k (2 * m) 0 (by dsimp; omega)
  simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one] at h0
  rw [h0]
  unfold Fval
  have hcond : 0 ≤ 2 * m ∧ (2 * m - 0) % 2 = 0 := by omega
  rw [if_pos hcond]
  simp
