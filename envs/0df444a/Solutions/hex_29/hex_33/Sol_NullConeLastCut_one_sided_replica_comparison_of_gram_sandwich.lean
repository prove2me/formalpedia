-- Prove2me | solution 1 for NullConeLastCut.one_sided_replica_comparison_of_gram_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T23:29:17.65113+00:00
-- url     : https://prove2.me/submissions/01674a46-09e8-454b-bc97-48de7452b689

import Theorems.hex_92.hex_c5.Thm_NullConeMarkedExterior_fixed_clock_projection_replica_retention
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

open scoped Matrix MatrixOrder ComplexOrder

private lemma trace_re_smul {n : Type*} [Fintype n]
    (c : ℝ) (M : Matrix n n ℂ) : (Matrix.trace (c • M)).re = c * M.trace.re := by
  rw [Matrix.trace_smul, Complex.real_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma trace_re_mono {n : Type*} [Fintype n]
    {M N : Matrix n n ℂ} (h : M ≤ N) : M.trace.re ≤ N.trace.re := by
  have hP := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).trace_nonneg
  rw [Matrix.trace_sub] at hP
  exact sub_nonneg.mp (Complex.nonneg_iff.mp hP).1

private lemma trace_square_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : 0 ≤ A) (hI : A ≤ 1) :
    (A^2).trace.re ≤ A.trace.re := by
  have hP := Matrix.nonneg_iff_posSemidef.mp hA
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hI)
  have nonnegTrace : 0 ≤ (A * (1 - A)).trace := by
    rw [hB, Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle']
    simpa [Matrix.mul_assoc] using (hP.mul_mul_conjTranspose_same B).trace_nonneg
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, ← pow_two] at nonnegTrace
  exact sub_nonneg.mp (Complex.nonneg_iff.mp nonnegTrace).1

private lemma compressed_gram_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (R G : Matrix n n ℂ) (hR : 0 ≤ R) (hRG : R ≤ G)
    (retained : ℝ) (positive : 0 < retained) (atMostOne : retained ≤ 1)
    (hTrace : 0 < R.trace.re) (hRetained : retained • G ≤ R) :
    R.trace.re ≤ G.trace.re ∧ retained^2 * (G^2).trace.re ≤ (R^2).trace.re := by
  classical
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR
  obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hRG)
  rw [Matrix.star_eq_conjTranspose] at hU hW
  let pad (M : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    Matrix.fromBlocks M 0 0 0
  have pad_trace (M : Matrix n n ℂ) : (pad M).trace.re = M.trace.re := by
    change (∑ i : n ⊕ n, pad M i i).re = M.trace.re
    rw [Fintype.sum_sum_type]
    simp [pad, Matrix.trace]
  have pad_mul (M N : Matrix n n ℂ) : pad M * pad N = pad (M * N) := by
    simp [pad, Matrix.fromBlocks_multiply]
  have pad_star (M : Matrix n n ℂ) : (pad M)ᴴ = pad Mᴴ := by
    simp [pad, Matrix.fromBlocks_conjTranspose]
  have pad_sub (M N : Matrix n n ℂ) : pad (M - N) = pad M - pad N := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [pad, Matrix.sub_apply]
  have pad_smul (t : ℝ) (M : Matrix n n ℂ) : pad (t • M) = t • pad M := by
    simp [pad, Matrix.fromBlocks_smul]
  let V : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks U 0 W 0
  let E : Matrix (n ⊕ n) (n ⊕ n) ℂ := pad 1
  have hE : Eᴴ = E := by simp [E, pad_star]
  have hE₂ : E * E = E := by simp [E, pad_mul]
  have hVg : Vᴴ * V = pad G := by
    have hsum : Uᴴ * U + Wᴴ * W = G := by rw [← hU, ← hW]; abel
    simp [V, pad, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hsum]
  have hVr : Vᴴ * E * V = pad R := by
    rw [Matrix.mul_assoc]
    simp [V, E, pad, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← hU]
  let δ := 1 - retained
  have hδ : 0 ≤ δ ∧ δ < 1 := ⟨sub_nonneg.mpr atMostOne, sub_lt_self 1 positive⟩
  have hGt : 0 < (Vᴴ * V).trace.re := by
    rw [hVg, pad_trace]
    exact hTrace.trans_le (trace_re_mono hRG)
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hRetained)
  have hXP : (pad (R - retained • G)).PosSemidef := by
    rw [hX, Matrix.star_eq_conjTranspose, ← pad_mul, ← pad_star]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hLossIdentity : δ • G - (G - R) = R - retained • G := by
    dsimp [δ]
    rw [sub_smul, one_smul]
    abel
  have hloss : (δ • (Vᴴ * V) - (Vᴴ * V - Vᴴ * E * V)).PosSemidef := by
    rw [hVg, hVr, ← pad_smul, ← pad_sub, ← pad_sub, hLossIdentity]
    exact hXP
  have out := NullConeMarkedExterior.fixed_clock_projection_replica_retention E V δ
    hE hE₂ hδ hGt hloss
  dsimp only at out
  rw [hVg, hVr, show 1 - δ = retained by dsimp [δ]; ring] at out
  simp only [pad_mul, pad_trace] at out
  exact ⟨out.2.2.1, by simpa [pow_two] using out.2.2.2.1⟩

theorem solution
    (size : ℕ → ℕ) (A S : (n : ℕ) → Matrix (Fin (size n)) (Fin (size n)) ℂ)
    (α β ρ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (positiveA : ∀ n, 0 ≤ A n) (contractionA : ∀ n, A n ≤ 1)
    (nonzeroA : ∀ n, 0 < (A n).trace.re) (_positiveS : ∀ n, 0 ≤ S n)
    (lower : ∀ n, α • S n ≤ A n) (upper : ∀ n, A n ≤ β • S n)
    (regular : ∀ n, ρ * (S n).trace.re ^ 2 ≤ ((S n) ^ 2).trace.re) :
    ∀ n, 0 < (A n).trace.re ∧
      ((A n) ^ 2).trace.re ≤ (A n).trace.re ∧
      (A n).trace.re ≤ β * (S n).trace.re ∧
      α ^ 2 * ((S n) ^ 2).trace.re ≤ ((A n) ^ 2).trace.re ∧
      ρ * (S n).trace.re ^ 2 ≤ ((S n) ^ 2).trace.re := by
  intro n
  have hTraceUpper := trace_re_mono (upper n)
  rw [trace_re_smul] at hTraceUpper
  have hTraceLower := trace_re_mono (lower n)
  rw [trace_re_smul] at hTraceLower
  have hS : 0 < (S n).trace.re := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hβ.le h))
      ((nonzeroA n).trans_le hTraceUpper)
  have hαβ : α ≤ β := by
    by_contra! h
    exact (not_lt_of_ge (hTraceLower.trans hTraceUpper)) (mul_lt_mul_of_pos_right h hS)
  have hScale : α / β * β = α := div_mul_cancel₀ α hβ.ne'
  have hRetain : (α / β) • (β • S n) ≤ A n := by
    rw [smul_smul, hScale]
    exact lower n
  obtain ⟨traceBound, squareBound⟩ := compressed_gram_bounds (A n) (β • S n)
    (positiveA n) (upper n) (α / β) (div_pos hα hβ)
    ((div_le_one hβ).mpr hαβ) (nonzeroA n) hRetain
  have squareScale : ((β • S n)^2).trace.re = β^2 * ((S n)^2).trace.re := by
    simp only [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_re_smul]
  rw [squareScale, ← mul_assoc, ← mul_pow, hScale] at squareBound
  rw [trace_re_smul] at traceBound
  exact ⟨nonzeroA n, trace_square_le_trace (positiveA n) (contractionA n),
    traceBound, squareBound, regular n⟩
