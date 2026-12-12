-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.block_inversion
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T23:11:25.992669+00:00
-- url     : https://prove2.me/submissions/5b9101e5-c8bd-427a-9529-5496274f9766

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces
import Definitions.hex_5f.hex_de.Def_QSVT19_Main_Setting
import Theorems.hex_cc.hex_e5.Thm_QSVT19_Main_corollary_10
import Theorems.hex_a8.hex_27.Thm_QSVT19_Main_corollary_8
import Theorems.hex_3d.hex_8d.Thm_QSVT19_Main_theorem_17
import Theorems.hex_75.hex_5e.Thm_QSVT19_Main_definition_11_svd_exists

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace BlockInversionProof

open QAlgorithms QAlgorithms.OptimalQLSPPaper QSVT19.Main
open scoped Matrix.Norms.L2Operator
open Polynomial

/-! ## Section 1: Spectral Norm, Unitary, and Block-Encoding Helpers -/

private lemma specNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : specNorm A = ‖A‖ := rfl

private lemma specNorm_mul_le {m n l : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
    specNorm (A * B) ≤ specNorm A * specNorm B :=
  Matrix.l2_opNorm_mul A B

private lemma specNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    specNorm U ≤ 1 := by
  rw [specNorm_eq_norm, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖act U x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact le_of_eq (act_norm_of_mem_unitaryGroup hU x)

private lemma norm_act_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖act A x‖ ≤ specNorm A * ‖x‖ := by
  rw [specNorm_eq_norm, Matrix.cstar_norm_def]
  exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) x

private lemma specNorm_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ i, ‖f i‖ ≤ δ) :
    specNorm (Matrix.diagonal f) ≤ δ := by
  rw [specNorm_eq_norm, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hδ fun x => ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal f) x‖ ^ 2 ≤
      (δ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : ι,
        ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal f) x) i‖ ^ 2 =
          ‖f i‖ ^ 2 * ‖x i‖ ^ 2 := by
      intro i
      change ‖(act (Matrix.diagonal f) x) i‖ ^ 2 = _
      simp [act, Matrix.mulVec_diagonal, mul_pow]
    simp_rw [hcoord]
    calc ∑ i : ι, ‖f i‖ ^ 2 * ‖x i‖ ^ 2
        ≤ ∑ i : ι, δ ^ 2 * ‖x i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2) (sq_nonneg _)
      _ = δ ^ 2 * ∑ i : ι, ‖x i‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (δ * ‖x‖) ^ 2 := by rw [← EuclideanSpace.norm_sq_eq]; ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal f) x),
    mul_nonneg hδ (norm_nonneg x)]

private def blockOf {κ ι : Type*} (z0 : κ) (A : Matrix (κ × ι) (κ × ι) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => A (z0, i) (z0, j)

private lemma specNorm_blockOf_le {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (z0 : κ) (A : Matrix (κ × ι) (κ × ι) ℂ) :
    specNorm (blockOf z0 A) ≤ specNorm A := by
  rw [specNorm_eq_norm, specNorm_eq_norm, Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let xLift : EuclideanSpace ℂ (κ × ι) :=
    WithLp.toLp 2 (fun p : κ × ι => if p.1 = z0 then x p.2 else 0)
  have hx_sq : ‖xLift‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z0]
    · refine Finset.sum_congr rfl fun i _ => by simp [xLift]
    · intro z _ hz
      exact Finset.sum_eq_zero fun i _ => by simp [xLift, hz]
    · intro hmem; exact absurd (Finset.mem_univ z0) hmem
  have hx_norm : ‖xLift‖ = ‖x‖ := by nlinarith [norm_nonneg xLift, norm_nonneg x]
  have hact : ∀ i : ι,
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x) i =
        (Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift) (z0, i) := by
    intro i
    change (act (blockOf z0 A) x) i = (act A xLift) (z0, i)
    simp only [act, Matrix.mulVec, dotProduct, blockOf, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
    · refine Finset.sum_congr rfl fun j _ => by simp [xLift]
    · intro z _ hz
      exact Finset.sum_eq_zero fun j _ => by simp [xLift, hz]
    · intro hmem; exact absurd (Finset.mem_univ z0) hmem
  have h_le_sq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hcoord : ∀ i : ι,
        ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x) i‖ ^ 2 =
          ‖(Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift) (z0, i)‖ ^ 2 :=
      fun i => by rw [hact i]
    simp_rw [hcoord]
    let g : κ → ℝ := fun z =>
      ∑ i : ι, ‖(Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift) (z, i)‖ ^ 2
    change g z0 ≤ ∑ z ∈ Finset.univ, g z
    exact Finset.single_le_sum (f := g) (fun z _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (Finset.mem_univ z0)
  have h_le : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x‖ ≤
      ‖Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift‖ := by
    by_contra hlt
    push Not at hlt
    have hsq : ‖Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift‖ ^ 2 <
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (blockOf z0 A) x‖ ^ 2 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A xLift)]
    linarith
  exact le_trans h_le (by
    simpa [hx_norm] using ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := κ × ι) (𝕜 := ℂ) A) xLift)

private lemma unitary_conjTranspose_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma submatrix_mem_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {M : Matrix κ κ ℂ}
    (hM : M ∈ Matrix.unitaryGroup κ ℂ) :
    M.submatrix e e ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [Matrix.star_eq_conjTranspose, show (M.submatrix e e)ᴴ = Mᴴ.submatrix e e from rfl,
    Matrix.submatrix_mul_equiv M Mᴴ e e e, ← Matrix.star_eq_conjTranspose, hM,
    Matrix.submatrix_one_equiv]

private lemma blockOf_eq_of_isBlockEncoding_zero {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {z0 : κ} {U : Matrix (κ × ι) (κ × ι) ℂ} {M : Matrix ι ι ℂ}
    (hU : IsBlockEncoding z0 U 1 0 M) :
    blockOf z0 U = M := by
  have hle : specNorm ((1 : ℂ) • blockOf z0 U - M) ≤ 0 := by
    simpa [blockOf] using hU.2
  have h0 : specNorm ((1 : ℂ) • blockOf z0 U - M) = 0 := le_antisymm hle (norm_nonneg _)
  rw [specNorm_eq_norm, norm_eq_zero, one_smul, sub_eq_zero] at h0
  exact h0

/-! ## Section 2: Fejér + Majority Reciprocal Approximation Polynomial -/

private lemma sum_id_range_real (m : ℕ) :
    2 * ∑ a ∈ Finset.range m, (a : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

private lemma sum_sq_range_real (m : ℕ) :
    6 * ∑ a ∈ Finset.range m, (a : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

private lemma sum_sq_diff_range_real (m : ℕ) :
    6 * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ((a : ℝ) - b) ^ 2 =
      (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) := by
  have hexp : ∀ a b : ℕ, ((a : ℝ) - b) ^ 2 = (a : ℝ) ^ 2 - 2 * (a : ℝ) * b + (b : ℝ) ^ 2 :=
    fun a b => by ring
  have hsum1 : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, (a : ℝ) ^ 2 =
      (m : ℝ) * ∑ a ∈ Finset.range m, (a : ℝ) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hcross : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, 2 * (a : ℝ) * b =
      2 * (∑ a ∈ Finset.range m, (a : ℝ)) * (∑ b ∈ Finset.range m, (b : ℝ)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum2 : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, (b : ℝ) ^ 2 =
      (m : ℝ) * ∑ b ∈ Finset.range m, (b : ℝ) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum1, hcross, hsum2]
  have h1 := sum_id_range_real m
  have h2 := sum_sq_range_real m
  nlinarith

private lemma chebyshev_T_eval_one (j : ℕ) :
    (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval 1 = 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
      match j with
      | 0 => simp [Polynomial.Chebyshev.T_zero]
      | 1 => simp [Polynomial.Chebyshev.T_one]
      | k + 2 =>
          have hT := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
          have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
          have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
          rw [hcast, hT]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_X]
          rw [← hcast1, ih (k + 1) (by omega), ih k (by omega)]
          norm_num

private def unitPt (z : ℝ) : ℂ :=
  ⟨1 - 2 * z ^ 2, 2 * z * Real.sqrt (1 - z ^ 2)⟩

private lemma normSq_eq_re_mul_star (z : ℂ) : Complex.normSq z = (z * star z).re := by
  simp [Complex.normSq_apply, Complex.mul_re]

private lemma one_sub_sq_nonneg_of_abs_le {z : ℝ} (hz : |z| ≤ 3 / 4) : 0 ≤ 1 - z ^ 2 := by
  have hsq : z ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  linarith

private lemma unitPt_normSq {z : ℝ} (hz : |z| ≤ 3 / 4) : Complex.normSq (unitPt z) = 1 := by
  have h0 : 0 ≤ 1 - z ^ 2 := one_sub_sq_nonneg_of_abs_le hz
  simp only [Complex.normSq_apply, unitPt]
  have hsqrt : Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - z ^ 2) = 1 - z ^ 2 :=
    Real.mul_self_sqrt h0
  nlinarith

private lemma unitPt_mul_star {z : ℝ} (hz : |z| ≤ 3 / 4) : unitPt z * star (unitPt z) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, unitPt_normSq hz, Complex.ofReal_one]

private lemma unitPt_norm {z : ℝ} (hz : |z| ≤ 3 / 4) : ‖unitPt z‖ = 1 := by
  have hsq : ‖unitPt z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, unitPt_normSq hz]
  nlinarith [norm_nonneg (unitPt z)]

private lemma unitPt_sub_one_norm {z : ℝ} (hz : |z| ≤ 3 / 4) : ‖unitPt z - 1‖ = 2 * |z| := by
  have h0 : 0 ≤ 1 - z ^ 2 := one_sub_sq_nonneg_of_abs_le hz
  have hsqrt : Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - z ^ 2) = 1 - z ^ 2 :=
    Real.mul_self_sqrt h0
  have hns : Complex.normSq (unitPt z - 1) = (2 * |z|) ^ 2 := by
    simp only [Complex.normSq_apply, unitPt, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero]
    rw [show (2 * |z|) ^ 2 = 4 * z ^ 2 by rw [mul_pow, sq_abs]; norm_num]
    nlinarith
  have hsq : ‖unitPt z - 1‖ ^ 2 = (2 * |z|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hns]
  nlinarith [norm_nonneg (unitPt z - 1), abs_nonneg z]

private lemma unitPt_pow_sub_one_norm_le {z : ℝ} (hz : |z| ≤ 3 / 4) (k : ℕ) :
    ‖unitPt z ^ k - 1‖ ≤ (k : ℝ) * (2 * |z|) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsplit : unitPt z ^ (k + 1) - 1 =
          unitPt z * (unitPt z ^ k - 1) + (unitPt z - 1) := by ring
      rw [hsplit]
      calc ‖unitPt z * (unitPt z ^ k - 1) + (unitPt z - 1)‖
          ≤ ‖unitPt z * (unitPt z ^ k - 1)‖ + ‖unitPt z - 1‖ := norm_add_le _ _
        _ = ‖unitPt z‖ * ‖unitPt z ^ k - 1‖ + ‖unitPt z - 1‖ := by rw [norm_mul]
        _ = ‖unitPt z ^ k - 1‖ + 2 * |z| := by rw [unitPt_norm hz, one_mul, unitPt_sub_one_norm hz]
        _ ≤ (k : ℝ) * (2 * |z|) + 2 * |z| := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * (2 * |z|) := by push_cast; ring

private lemma unitPt_pow_diff_norm_le {z : ℝ} (hz : |z| ≤ 3 / 4) (a b : ℕ) :
    ‖unitPt z ^ a - unitPt z ^ b‖ ≤ |(a : ℝ) - b| * (2 * |z|) := by
  rcases le_total a b with hab | hba
  · have hfac : unitPt z ^ a - unitPt z ^ b = -(unitPt z ^ a * (unitPt z ^ (b - a) - 1)) := by
      have : unitPt z ^ b = unitPt z ^ a * unitPt z ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_of_le hab]
      rw [this]; ring
    rw [hfac, norm_neg, norm_mul, norm_pow, unitPt_norm hz, one_pow, one_mul]
    have hle := unitPt_pow_sub_one_norm_le hz (b - a)
    have hcast : ((b - a : ℕ) : ℝ) = |(a : ℝ) - b| := by
      rw [Nat.cast_sub hab, abs_of_nonpos (by linarith [show (a : ℝ) ≤ b by exact_mod_cast hab])]
      ring
    simpa [hcast] using hle
  · have hfac : unitPt z ^ a - unitPt z ^ b = unitPt z ^ b * (unitPt z ^ (a - b) - 1) := by
      have : unitPt z ^ a = unitPt z ^ b * unitPt z ^ (a - b) := by
        rw [← pow_add, Nat.add_sub_of_le hba]
      rw [this]; ring
    rw [hfac, norm_mul, norm_pow, unitPt_norm hz, one_pow, one_mul]
    have hle := unitPt_pow_sub_one_norm_le hz (a - b)
    have hcast : ((a - b : ℕ) : ℝ) = |(a : ℝ) - b| := by
      rw [Nat.cast_sub hba, abs_of_nonneg (by linarith [show (b : ℝ) ≤ a by exact_mod_cast hba])]
    simpa [hcast] using hle

private lemma unitPt_sq_add_one {z : ℝ} (hz : |z| ≤ 3 / 4) :
    unitPt z ^ 2 + 1 = ((2 * (1 - 2 * z ^ 2) : ℝ) : ℂ) * unitPt z := by
  have h0 : 0 ≤ 1 - z ^ 2 := one_sub_sq_nonneg_of_abs_le hz
  have hsqrt : Real.sqrt (1 - z * z) * Real.sqrt (1 - z * z) = 1 - z * z := by
    simpa [pow_two] using Real.mul_self_sqrt h0
  apply Complex.ext
  · simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, unitPt,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [hsqrt]
  · simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, add_zero, unitPt,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    ring

private lemma unitPt_pow_re {z : ℝ} (hz : |z| ≤ 3 / 4) (j : ℕ) :
    (unitPt z ^ j).re = (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (1 - 2 * z ^ 2) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
      match j with
      | 0 => simp [Polynomial.Chebyshev.T_zero]
      | 1 => simp [Polynomial.Chebyshev.T_one, unitPt]
      | k + 2 =>
          have hrec : unitPt z ^ (k + 2) =
              ((2 * (1 - 2 * z ^ 2) : ℝ) : ℂ) * unitPt z ^ (k + 1) - unitPt z ^ k := by
            have h2 := congrArg (· * unitPt z ^ k) (unitPt_sq_add_one hz)
            calc unitPt z ^ (k + 2)
                = unitPt z ^ 2 * unitPt z ^ k := by ring
              _ = (unitPt z ^ 2 + 1) * unitPt z ^ k - unitPt z ^ k := by ring
              _ = (((2 * (1 - 2 * z ^ 2) : ℝ) : ℂ) * unitPt z) * unitPt z ^ k - unitPt z ^ k := by
                    rw [h2]
              _ = ((2 * (1 - 2 * z ^ 2) : ℝ) : ℂ) * unitPt z ^ (k + 1) - unitPt z ^ k := by ring
          have hre : (unitPt z ^ (k + 2)).re =
              2 * (1 - 2 * z ^ 2) * (unitPt z ^ (k + 1)).re - (unitPt z ^ k).re := by
            rw [hrec, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring
          have hT := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
          have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
          have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
          rw [hre, hcast, hT]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_X]
          rw [← hcast1, ih (k + 1) (by omega), ih k (by omega)]

private lemma sum_unit_pow_re (u : ℂ) (hu : u * star u = 1) (m : ℕ) :
    ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, (u ^ a * star u ^ b).re =
      (m : ℝ) + 2 * ∑ j ∈ Finset.Icc 1 (m - 1), ((m - j : ℕ) : ℝ) * (u ^ j).re := by
  have hstar_mul : star u * u = 1 := by rw [mul_comm]; exact hu
  have hpow_cancel : ∀ a b : ℕ, a ≤ b → u ^ a * star u ^ b = star (u ^ (b - a)) := by
    intro a b hab
    have hb : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
    conv_lhs => rw [hb, pow_add, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul, ← star_pow]
  have hpow_cancel' : ∀ a b : ℕ, b ≤ a → u ^ a * star u ^ b = u ^ (a - b) := by
    intro a b hba
    have ha : a = (a - b) + b := (Nat.sub_add_cancel hba).symm
    conv_lhs => rw [ha, pow_add, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      have hdiag : (u ^ m * star u ^ m).re = 1 := by
        rw [hpow_cancel' m m le_rfl, Nat.sub_self, pow_zero, Complex.one_re]
      have hrow : ∑ a ∈ Finset.range m, (u ^ a * star u ^ m).re =
          ∑ j ∈ Finset.Icc 1 m, (u ^ j).re := by
        have h1 : ∑ a ∈ Finset.range m, (u ^ a * star u ^ m).re =
            ∑ a ∈ Finset.range m, (u ^ (m - a)).re := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ham : a ≤ m := (Finset.mem_range.mp ha).le
          rw [hpow_cancel a m ham, Complex.star_def, Complex.conj_re]
        rw [h1]
        have hbij : ∑ a ∈ Finset.range m, (u ^ (m - a)).re =
            ∑ j ∈ Finset.Icc 1 m, (u ^ j).re := by
          refine Finset.sum_bij (fun a _ => m - a)
            (fun a ha => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp ha; omega, Nat.sub_le _ _⟩)
            (fun a₁ ha₁ a₂ ha₂ h => by
              have h1 := Finset.mem_range.mp ha₁
              have h2 := Finset.mem_range.mp ha₂
              omega)
            (fun j hj => by
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
              exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun _ _ => rfl)
        exact hbij
      have hcol : ∑ b ∈ Finset.range m, (u ^ m * star u ^ b).re =
          ∑ j ∈ Finset.Icc 1 m, (u ^ j).re := by
        have h1 : ∑ b ∈ Finset.range m, (u ^ m * star u ^ b).re =
            ∑ b ∈ Finset.range m, (u ^ (m - b)).re := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [hpow_cancel' m b (Finset.mem_range.mp hb).le]
        rw [h1]
        refine Finset.sum_bij (fun b _ => m - b)
          (fun b hb => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hb; omega, Nat.sub_le _ _⟩)
          (fun b₁ hb₁ b₂ hb₂ h => by
            have h1 := Finset.mem_range.mp hb₁
            have h2 := Finset.mem_range.mp hb₂
            omega)
          (fun j hj => by
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
            exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun _ _ => rfl)
      have hlhs : ∑ x ∈ Finset.range m, ((∑ b ∈ Finset.range m, (u ^ x * star u ^ b).re) +
            (u ^ x * star u ^ m).re) +
            ((∑ b ∈ Finset.range m, (u ^ m * star u ^ b).re) + (u ^ m * star u ^ m).re) =
          (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, (u ^ a * star u ^ b).re) +
            1 + 2 * ∑ j ∈ Finset.Icc 1 m, (u ^ j).re := by
        rw [Finset.sum_add_distrib, hrow, hcol, hdiag]
        ring
      rw [hlhs, ih]
      simp only [Nat.add_sub_cancel]
      rcases m with _ | m
      · simp
      · have hsplit : ∑ j ∈ Finset.Icc 1 (m + 1), ((m + 1 + 1 - j : ℕ) : ℝ) * (u ^ j).re =
            ∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) * (u ^ j).re +
              ∑ j ∈ Finset.Icc 1 (m + 1), (u ^ j).re := by
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have hsub1 : ((m + 1 + 1 - (m + 1) : ℕ) : ℝ) = 1 := by simp
          have hsum_congr : ∑ j ∈ Finset.Icc 1 m, ((m + 1 + 1 - j : ℕ) : ℝ) * (u ^ j).re =
              ∑ j ∈ Finset.Icc 1 m, (((m + 1 - j : ℕ) : ℝ) + 1) * (u ^ j).re := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
            have hcast : ((m + 1 + 1 - j : ℕ) : ℝ) = ((m + 1 - j : ℕ) : ℝ) + 1 := by
              rw [show m + 1 + 1 - j = (m + 1 - j) + 1 by omega]
              push_cast; ring
            rw [hcast]
          rw [hsum_congr]
          simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
          rw [hsub1, one_mul]
          ring
        rw [Nat.add_sub_cancel, hsplit]
        push_cast
        ring

private def fejerPoly (m : ℕ) (α : ℝ) : ℝ[X] :=
  C (1 - (m : ℝ)⁻¹) -
    C (2 / (m : ℝ) ^ 2) *
      ∑ j ∈ Finset.Icc 1 (m - 1),
        C ((m - j : ℕ) : ℝ) *
          (Polynomial.Chebyshev.T ℝ (j : ℤ)).comp (1 - C (2 * α ^ 2) * X ^ 2)

private lemma fejerPoly_even (m : ℕ) (α : ℝ) :
    (fejerPoly m α).comp (-X) = fejerPoly m α := by
  have hinner : (1 - C (2 * α ^ 2) * X ^ 2).comp (-X) = 1 - C (2 * α ^ 2) * X ^ 2 := by
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, neg_sq]
  simp only [fejerPoly, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.sum_comp, Polynomial.comp_assoc, hinner]

private lemma fejerPoly_natDegree_le (m : ℕ) (α : ℝ) :
    (fejerPoly m α).natDegree ≤ 2 * (m - 1) := by
  unfold fejerPoly
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  rw [Polynomial.natDegree_C, max_eq_right (Nat.zero_le _)]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hjm : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
  have h1 : (C ((m - j : ℕ) : ℝ) *
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).comp (1 - C (2 * α ^ 2) * X ^ 2)).natDegree ≤
      ((Polynomial.Chebyshev.T ℝ (j : ℤ)).comp (1 - C (2 * α ^ 2) * X ^ 2)).natDegree := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
  have h2 : ((Polynomial.Chebyshev.T ℝ (j : ℤ)).comp (1 - C (2 * α ^ 2) * X ^ 2)).natDegree ≤
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).natDegree * (1 - C (2 * α ^ 2) * X ^ 2).natDegree :=
    Polynomial.natDegree_comp_le
  have h3 : (Polynomial.Chebyshev.T ℝ (j : ℤ)).natDegree = j := by
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have h4 : (1 - C (2 * α ^ 2) * X ^ 2).natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_one, max_eq_right (Nat.zero_le _)]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  calc (C ((m - j : ℕ) : ℝ) *
        (Polynomial.Chebyshev.T ℝ (j : ℤ)).comp (1 - C (2 * α ^ 2) * X ^ 2)).natDegree
      ≤ j * 2 := h1.trans (h2.trans (by rw [h3]; exact Nat.mul_le_mul_left j h4))
    _ ≤ 2 * (m - 1) := by nlinarith

private lemma fejerPoly_eval_zero (m : ℕ) (hm : 1 ≤ m) (α : ℝ) :
    (fejerPoly m α).eval 0 = 0 := by
  simp only [fejerPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero,
    chebyshev_T_eval_one, mul_one]
  have hsum : 2 * ∑ j ∈ Finset.Icc 1 (m - 1), ((m - j : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have hbij : ∑ j ∈ Finset.Icc 1 (m - 1), ((m - j : ℕ) : ℝ) =
        ∑ k ∈ Finset.range m, (k : ℝ) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm1, Finset.sum_range_succ']
      simp only [Nat.cast_zero, add_zero]
      refine Finset.sum_bij (fun j _ => m - j - 1)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1 := Finset.mem_Icc.mp hj₁
          have h2 := Finset.mem_Icc.mp hj₂
          omega)
        (fun k hk => ⟨m - 1 - k, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega,
          by have := Finset.mem_range.mp hk; omega⟩, by have := Finset.mem_range.mp hk; omega⟩)
        (fun j hj => by
          have h1 := Finset.mem_Icc.mp hj
          have : m - j = (m - j - 1) + 1 := by omega
          rw [this]; push_cast; ring)
    rw [hbij, sum_id_range_real m]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_eq_mul_div, hsum]
  field_simp [hm0]
  ring

private lemma fejerPoly_eval_eq_one_sub_normSq {m : ℕ} (hm : 1 ≤ m) {α x : ℝ}
    (hz : |α * x| ≤ 3 / 4) :
    (fejerPoly m α).eval x =
      1 - ‖((m : ℂ)⁻¹) * ∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu := unitPt_mul_star hz
  have hnormSq : Complex.normSq (∑ a ∈ Finset.range m, unitPt (α * x) ^ a) =
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, (unitPt (α * x) ^ a * star (unitPt (α * x)) ^ b).re := by
    rw [normSq_eq_re_mul_star, star_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [star_pow]
  have hS : ‖((m : ℂ)⁻¹) * ∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖ ^ 2 =
      ((m : ℝ) ^ 2)⁻¹ *
        ((m : ℝ) + 2 * ∑ j ∈ Finset.Icc 1 (m - 1), ((m - j : ℕ) : ℝ) *
          (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (1 - 2 * (α * x) ^ 2)) := by
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow, ← Complex.normSq_eq_norm_sq,
      hnormSq, sum_unit_pow_re (unitPt (α * x)) hu m]
    congr 2
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [unitPt_pow_re hz j]
  rw [hS]
  simp only [fejerPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]
  have harg : 1 - 2 * α ^ 2 * x ^ 2 = 1 - 2 * (α * x) ^ 2 := by ring
  rw [harg]
  field_simp [hm0]
  ring

private lemma fejerPoly_eval_eq_avg_diff {m : ℕ} (hm : 1 ≤ m) {α x : ℝ}
    (hz : |α * x| ≤ 3 / 4) :
    (fejerPoly m α).eval x =
      (2 * (m : ℝ) ^ 2)⁻¹ *
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          ‖unitPt (α * x) ^ a - unitPt (α * x) ^ b‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu := unitPt_mul_star hz
  have hpair : ∀ a b : ℕ,
      ‖unitPt (α * x) ^ a - unitPt (α * x) ^ b‖ ^ 2 =
        2 - (unitPt (α * x) ^ a * star (unitPt (α * x)) ^ b).re -
          (unitPt (α * x) ^ b * star (unitPt (α * x)) ^ a).re := by
    intro a b
    rw [← Complex.normSq_eq_norm_sq, normSq_eq_re_mul_star, star_sub, sub_mul, mul_sub, mul_sub]
    have haa : (unitPt (α * x) ^ a * star (unitPt (α * x)) ^ a).re = 1 := by
      rw [← star_pow, ← normSq_eq_re_mul_star, map_pow, unitPt_normSq hz, one_pow]
    have hbb : (unitPt (α * x) ^ b * star (unitPt (α * x)) ^ b).re = 1 := by
      rw [← star_pow, ← normSq_eq_re_mul_star, map_pow, unitPt_normSq hz, one_pow]
    simp only [Complex.sub_re]
    rw [star_pow, star_pow, haa, hbb]
    ring
  simp_rw [hpair, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hswap : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
      (unitPt (α * x) ^ b * star (unitPt (α * x)) ^ a).re =
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        (unitPt (α * x) ^ a * star (unitPt (α * x)) ^ b).re := by
    rw [Finset.sum_comm]
  rw [hswap]
  have hnormSq : Complex.normSq (∑ a ∈ Finset.range m, unitPt (α * x) ^ a) =
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        (unitPt (α * x) ^ a * star (unitPt (α * x)) ^ b).re := by
    rw [normSq_eq_re_mul_star, star_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [star_pow]
  have h2norm : ‖((m : ℂ)⁻¹) * ∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖ ^ 2 =
      ((m : ℝ) ^ 2)⁻¹ *
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          (unitPt (α * x) ^ a * star (unitPt (α * x)) ^ b).re := by
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow, ← Complex.normSq_eq_norm_sq,
      hnormSq]
  rw [fejerPoly_eval_eq_one_sub_normSq hm hz, h2norm]
  field_simp [hm0]
  ring

private lemma fejerPoly_nonneg_le_one {m : ℕ} (hm : 1 ≤ m) {α x : ℝ} (hz : |α * x| ≤ 3 / 4) :
    0 ≤ (fejerPoly m α).eval x ∧ (fejerPoly m α).eval x ≤ 1 := by
  constructor
  · rw [fejerPoly_eval_eq_avg_diff hm hz]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
  · rw [fejerPoly_eval_eq_one_sub_normSq hm hz]
    linarith [sq_nonneg ‖((m : ℂ)⁻¹) * ∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖]

private lemma fejerPoly_small_bound {B : ℝ} (hB : 1 ≤ B) {x : ℝ} (hx : |x| ≤ 1) :
    let m := Nat.ceil (2 * B)
    let α := (3 * B) / (2 * (m : ℝ))
    (fejerPoly m α).eval x ≤ (3 / 4) * (B * x) ^ 2 := by
  intro m α
  have hm_ge : 2 * B ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : 2 ≤ m := by exact_mod_cast le_trans (by linarith : (2 : ℝ) ≤ 2 * B) hm_ge
  have hm_pos : (0 : ℝ) < m := by positivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 3 / 4 := by
    dsimp [α]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hz : |α * x| ≤ 3 / 4 := by
    rw [abs_mul, abs_of_pos hα_pos]
    calc α * |x| ≤ α * 1 := mul_le_mul_of_nonneg_left hx hα_pos.le
      _ ≤ 3 / 4 := by linarith
  rw [fejerPoly_eval_eq_avg_diff (by omega) hz]
  have hdiff_le : ∀ a b : ℕ,
      ‖unitPt (α * x) ^ a - unitPt (α * x) ^ b‖ ^ 2 ≤
        ((a : ℝ) - b) ^ 2 * (4 * (α * x) ^ 2) := by
    intro a b
    have h1 := unitPt_pow_diff_norm_le hz a b
    have h2 : (|(a : ℝ) - b| * (2 * |α * x|)) ^ 2 = ((a : ℝ) - b) ^ 2 * (4 * (α * x) ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    calc ‖unitPt (α * x) ^ a - unitPt (α * x) ^ b‖ ^ 2
        ≤ (|(a : ℝ) - b| * (2 * |α * x|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ((a : ℝ) - b) ^ 2 * (4 * (α * x) ^ 2) := h2
  have h6 : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ((a : ℝ) - b) ^ 2 =
      (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 6 := by
    linarith [sum_sq_diff_range_real m]
  have hsum_le : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        ‖unitPt (α * x) ^ a - unitPt (α * x) ^ b‖ ^ 2 ≤
      (4 * (α * x) ^ 2) * ((m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 6) := by
    calc ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          ‖unitPt (α * x) ^ a - unitPt (α * x) ^ b‖ ^ 2
        ≤ ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
            ((a : ℝ) - b) ^ 2 * (4 * (α * x) ^ 2) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hdiff_le a b
      _ = (4 * (α * x) ^ 2) * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ((a : ℝ) - b) ^ 2 := by
          simp_rw [← Finset.sum_mul]
          ring
      _ = (4 * (α * x) ^ 2) * ((m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 6) := by rw [h6]
  have hmα : (m : ℝ) * α = 3 / 2 * B := by
    dsimp [α]
    field_simp [hm_pos.ne']
  calc (2 * (m : ℝ) ^ 2)⁻¹ *
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          ‖unitPt (α * x) ^ a - unitPt (α * x) ^ b‖ ^ 2
      ≤ (2 * (m : ℝ) ^ 2)⁻¹ * ((4 * (α * x) ^ 2) * ((m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1) / 6)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((m : ℝ) ^ 2 - 1) / 3 * (α * x) ^ 2 := by
        field_simp [hm_pos.ne']
        ring
    _ ≤ (m : ℝ) ^ 2 / 3 * (α * x) ^ 2 := by
        gcongr; linarith
    _ = ((m : ℝ) * α * x) ^ 2 / 3 := by ring
    _ = (3 / 2 * B * x) ^ 2 / 3 := by rw [hmα]
    _ = (3 / 4) * (B * x) ^ 2 := by ring

private lemma fejerPoly_large_bound {B : ℝ} (hB : 1 ≤ B) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1) :
    let m := Nat.ceil (2 * B)
    let α := (3 * B) / (2 * (m : ℝ))
    1 - (fejerPoly m α).eval x ≤ 4 / (9 * (B * x) ^ 2) := by
  intro m α
  have hm_ge : 2 * B ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : 2 ≤ m := by exact_mod_cast le_trans (by linarith : (2 : ℝ) ≤ 2 * B) hm_ge
  have hm_pos : (0 : ℝ) < m := by positivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 3 / 4 := by
    dsimp [α]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hz : |α * x| ≤ 3 / 4 := by
    rw [abs_mul, abs_of_pos hα_pos]
    calc α * |x| ≤ α * 1 := mul_le_mul_of_nonneg_left hx hα_pos.le
      _ ≤ 3 / 4 := by linarith
  rw [fejerPoly_eval_eq_one_sub_normSq (by omega) hz]
  have htele : (unitPt (α * x) - 1) * ∑ a ∈ Finset.range m, unitPt (α * x) ^ a =
      unitPt (α * x) ^ m - 1 := by
    rw [mul_comm, geom_sum_mul]
  have hnorm_tele : ‖unitPt (α * x) - 1‖ * ‖∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖ ≤ 2 := by
    rw [← norm_mul, htele]
    calc ‖unitPt (α * x) ^ m - 1‖ ≤ ‖unitPt (α * x) ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, unitPt_norm hz, one_pow, norm_one]; norm_num
  have h2z_pos : 0 < 2 * |α * x| := by
    have : |α * x| = α * |x| := by rw [abs_mul, abs_of_pos hα_pos]
    have : 0 < |x| := abs_pos.mpr hx0
    positivity
  have hS_le : ‖((m : ℂ)⁻¹) * ∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖ ≤
      2 / (3 * B * |x|) := by
    have h1 : ‖∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖ ≤ 2 / (2 * |α * x|) := by
      rw [le_div_iff₀ h2z_pos, mul_comm]
      simpa [unitPt_sub_one_norm hz] using hnorm_tele
    have hmα : (m : ℝ) * α = 3 / 2 * B := by
      dsimp [α]; field_simp [hm_pos.ne']
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (m : ℝ)⁻¹ * ‖∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖
        ≤ (m : ℝ)⁻¹ * (2 / (2 * |α * x|)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / ((m : ℝ) * α * |x|) := by
          rw [abs_mul, abs_of_pos hα_pos]
          field_simp [hm_pos.ne', hα_pos.ne', (abs_pos.mpr hx0).ne']
      _ = 2 / (3 * B * |x|) := by rw [hmα]; ring
  calc 1 - (1 - ‖((m : ℂ)⁻¹) * ∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖ ^ 2)
      = ‖((m : ℂ)⁻¹) * ∑ a ∈ Finset.range m, unitPt (α * x) ^ a‖ ^ 2 := by ring
    _ ≤ (2 / (3 * B * |x|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS_le 2
    _ = 4 / (9 * (B * x) ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, sq_abs]
        ring

private def majPoly (s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc (s + 1) (2 * s + 1),
    C ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * X ^ j * (1 - X) ^ (2 * s + 1 - j)

private lemma majPoly_eval_zero (s : ℕ) : (majPoly s).eval 0 = 0 := by
  simp only [majPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  simp [zero_pow hj1]

private lemma majPoly_natDegree_le (s : ℕ) : (majPoly s).natDegree ≤ 2 * s + 1 := by
  unfold majPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  dsimp
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hjm : j ≤ 2 * s + 1 := (Finset.mem_Icc.mp hj).2
  have h1 : (C ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * X ^ j * (1 - X) ^ (2 * s + 1 - j)).natDegree ≤
      (C ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * X ^ j).natDegree +
        ((1 - X : ℝ[X]) ^ (2 * s + 1 - j)).natDegree := Polynomial.natDegree_mul_le
  have h2 : (C ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * X ^ j).natDegree ≤ j := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  have h3 : ((1 - X : ℝ[X]) ^ (2 * s + 1 - j)).natDegree ≤ 2 * s + 1 - j := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1x : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    simpa using Nat.mul_le_mul_left (2 * s + 1 - j) h1x
  omega

private lemma majPoly_eval_bounds (s : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (majPoly s).eval t ∧ (majPoly s).eval t ≤ 1 ∧
      1 - (majPoly s).eval t =
        ∑ j ∈ Finset.range (s + 1),
          ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) := by
  have hbinom : ∑ j ∈ Finset.range (2 * s + 2),
      ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) = 1 := by
    calc ∑ j ∈ Finset.range (2 * s + 2),
          ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j)
        = ∑ j ∈ Finset.range (2 * s + 1 + 1),
            t ^ j * (1 - t) ^ (2 * s + 1 - j) * ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (t + (1 - t)) ^ (2 * s + 1) := (add_pow t (1 - t) (2 * s + 1)).symm
      _ = 1 := by simp
  have hsplit : Finset.range (2 * s + 2) =
      Finset.range (s + 1) ∪ Finset.Icc (s + 1) (2 * s + 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Icc (s + 1) (2 * s + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have := Finset.mem_range.mp hj1
    have := Finset.mem_Icc.mp hj2
    omega
  have heval : (majPoly s).eval t =
      ∑ j ∈ Finset.Icc (s + 1) (2 * s + 1),
        ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) := by
    simp [majPoly, Polynomial.eval_finsetSum]
  rw [hsplit, Finset.sum_union hdisj, ← heval] at hbinom
  have hlow_nonneg : 0 ≤ ∑ j ∈ Finset.range (s + 1),
      ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    positivity
  have hhigh_nonneg : 0 ≤ (majPoly s).eval t := by
    rw [heval]
    refine Finset.sum_nonneg fun j _ => ?_
    have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    positivity
  refine ⟨hhigh_nonneg, by linarith, by linarith⟩

private lemma succ_mul_choose_succ (n j : ℕ) :
    (j + 1) * Nat.choose (n + 1) (j + 1) = (n + 1) * Nat.choose n j := by
  induction n generalizing j with
  | zero =>
      cases j with
      | zero => simp
      | succ j => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)]
  | succ n ih =>
      cases j with
      | zero => simp
      | succ j =>
          calc
            (j + 1 + 1) * (n + 1 + 1).choose (j + 1 + 1)
                = (j + 1 + 1) * ((n + 1).choose (j + 1) + (n + 1).choose (j + 1 + 1)) := by
                    rw [Nat.choose_succ_succ (n + 1) (j + 1)]
            _ = (j + 1) * (n + 1).choose (j + 1) + (n + 1).choose (j + 1) +
                  (j + 1 + 1) * (n + 1).choose (j + 1 + 1) := by ring
            _ = (n + 1) * n.choose j + (n + 1).choose (j + 1) + (n + 1) * n.choose (j + 1) := by
                    rw [ih j, ih (j + 1)]
            _ = (n + 1) * (n.choose j + n.choose (j + 1)) + (n + 1).choose (j + 1) := by ring
            _ = (n + 1) * (n + 1).choose (j + 1) + (n + 1).choose (j + 1) := by
                    rw [← Nat.choose_succ_succ n j]
            _ = (n + 1 + 1) * (n + 1).choose (j + 1) := by ring

private lemma majPoly_markov_bound (s : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (majPoly s).eval t ≤ 2 * t := by
  have heval : (majPoly s).eval t =
      ∑ j ∈ Finset.Icc (s + 1) (2 * s + 1),
        ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) := by
    simp [majPoly, Polynomial.eval_finsetSum]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hstep1 : ((s + 1 : ℕ) : ℝ) * (majPoly s).eval t ≤
      ∑ j ∈ Finset.Icc (s + 1) (2 * s + 1),
        (j : ℝ) * ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) := by
    rw [heval, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_ge : ((s + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hnonneg : 0 ≤ ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) := by
      positivity
    nlinarith
  have hstep2 : ∑ j ∈ Finset.Icc (s + 1) (2 * s + 1),
        (j : ℝ) * ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) ≤
      ∑ j ∈ Finset.range (2 * s + 2),
        (j : ℝ) * ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j _ _ => by positivity)
  have hmean : ∑ j ∈ Finset.range (2 * s + 2),
        (j : ℝ) * ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) =
      ((2 * s + 1 : ℕ) : ℝ) * t := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (2 * s + 1),
        ((j + 1 : ℕ) : ℝ) * ((Nat.choose (2 * s + 1) (j + 1) : ℕ) : ℝ) * t ^ (j + 1) *
            (1 - t) ^ (2 * s + 1 - (j + 1)) =
          ((2 * s + 1 : ℕ) : ℝ) * t *
            (((Nat.choose (2 * s) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s - j)) := by
      intro j _
      have hch : ((j + 1 : ℕ) : ℝ) * ((Nat.choose (2 * s + 1) (j + 1) : ℕ) : ℝ) =
          ((2 * s + 1 : ℕ) : ℝ) * ((Nat.choose (2 * s) j : ℕ) : ℝ) := by
        exact_mod_cast succ_mul_choose_succ (2 * s) j
      have hexp : 2 * s + 1 - (j + 1) = 2 * s - j := by omega
      rw [hexp, mul_assoc ((j + 1 : ℕ) : ℝ) _ _, ← mul_assoc ((j + 1 : ℕ) : ℝ) _ _, hch,
        pow_succ']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbinom : ∑ j ∈ Finset.range (2 * s + 1),
        ((Nat.choose (2 * s) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s - j) = 1 := by
      calc ∑ j ∈ Finset.range (2 * s + 1),
            ((Nat.choose (2 * s) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s - j)
          = ∑ j ∈ Finset.range (2 * s + 1),
              t ^ j * (1 - t) ^ (2 * s - j) * ((Nat.choose (2 * s) j : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (t + (1 - t)) ^ (2 * s) := (add_pow t (1 - t) (2 * s)).symm
        _ = 1 := by simp
    rw [hbinom, mul_one]
  have hs1 : (0 : ℝ) < (s + 1 : ℕ) := by positivity
  have hle : ((s + 1 : ℕ) : ℝ) * (majPoly s).eval t ≤ ((2 * s + 1 : ℕ) : ℝ) * t :=
    hstep1.trans (hstep2.trans hmean.le)
  have hle2 : ((2 * s + 1 : ℕ) : ℝ) * t ≤ 2 * ((s + 1 : ℕ) : ℝ) * t := by
    have : ((2 * s + 1 : ℕ) : ℝ) ≤ 2 * ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right this ht0
  have : ((s + 1 : ℕ) : ℝ) * (majPoly s).eval t ≤ ((s + 1 : ℕ) : ℝ) * (2 * t) := by
    linarith
  exact le_of_mul_le_mul_left this hs1

private lemma sum_range_choose_half (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (Nat.choose (2 * s + 1) j : ℝ) = (2 : ℝ) ^ (2 * s) := by
  have hnat : ∑ j ∈ Finset.range (s + 1), Nat.choose (2 * s + 1) j = 2 ^ (2 * s) := by
    have hfull : ∑ j ∈ Finset.range (2 * s + 2), Nat.choose (2 * s + 1) j = 2 ^ (2 * s + 1) := by
      have h := add_pow (1 : ℕ) 1 (2 * s + 1)
      simpa using h.symm
    have hsplit : Finset.range (2 * s + 2) =
        Finset.range (s + 1) ∪ Finset.Icc (s + 1) (2 * s + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Icc (s + 1) (2 * s + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have := Finset.mem_range.mp hj1
      have := Finset.mem_Icc.mp hj2
      omega
    have hsym : ∑ j ∈ Finset.Icc (s + 1) (2 * s + 1), Nat.choose (2 * s + 1) j =
        ∑ j ∈ Finset.range (s + 1), Nat.choose (2 * s + 1) j := by
      refine Finset.sum_bij (fun j _ => 2 * s + 1 - j)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1 := Finset.mem_Icc.mp hj₁
          have h2 := Finset.mem_Icc.mp hj₂
          omega)
        (fun k hk => ⟨2 * s + 1 - k, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega,
          by have := Finset.mem_range.mp hk; omega⟩, by have := Finset.mem_range.mp hk; omega⟩)
        (fun j hj => (Nat.choose_symm (Finset.mem_Icc.mp hj).2).symm)
    rw [hsplit, Finset.sum_union hdisj, hsym] at hfull
    have hpow : 2 ^ (2 * s + 1) = 2 * 2 ^ (2 * s) := by rw [pow_succ']
    omega
  exact_mod_cast hnat

private lemma majPoly_tail_bound (s : ℕ) {t : ℝ} (ht_lo : 5 / 9 ≤ t) (ht_hi : t ≤ 1) :
    1 - (majPoly s).eval t ≤ (80 / 81 : ℝ) ^ s := by
  have ht0 : 0 ≤ t := by linarith
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht_hi
  have h1t_le_t : 1 - t ≤ t := by linarith
  have h1t_le_1 : 1 - t ≤ 1 := by linarith
  rw [(majPoly_eval_bounds s ht0 ht_hi).2.2]
  have hterm : ∀ j ∈ Finset.range (s + 1),
      ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j) ≤
        ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * (t * (1 - t)) ^ s := by
    intro j hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : t ^ j * (1 - t) ^ (2 * s + 1 - j) ≤ (t * (1 - t)) ^ s := by
      have hexp : 2 * s + 1 - j = (s - j) + s + 1 := by omega
      rw [hexp, pow_add, pow_add, pow_one, mul_pow]
      have h1 : (1 - t) ^ (s - j) ≤ t ^ (s - j) := pow_le_pow_left₀ h1t0 h1t_le_t _
      have h2 : t ^ j * ((1 - t) ^ (s - j) * (1 - t) ^ s * (1 - t)) ≤
          t ^ j * (t ^ (s - j) * (1 - t) ^ s * 1) := by
        gcongr
      calc t ^ j * ((1 - t) ^ (s - j) * (1 - t) ^ s * (1 - t))
          ≤ t ^ j * (t ^ (s - j) * (1 - t) ^ s * 1) := h2
        _ = t ^ (j + (s - j)) * (1 - t) ^ s := by rw [pow_add]; ring
        _ = t ^ s * (1 - t) ^ s := by rw [Nat.add_sub_of_le hjs]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hquad : 4 * (t * (1 - t)) ≤ 80 / 81 := by
    nlinarith [sq_nonneg (t - 5 / 9)]
  calc ∑ j ∈ Finset.range (s + 1),
        ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (2 * s + 1 - j)
      ≤ ∑ j ∈ Finset.range (s + 1),
          ((Nat.choose (2 * s + 1) j : ℕ) : ℝ) * (t * (1 - t)) ^ s :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (s + 1), (Nat.choose (2 * s + 1) j : ℝ)) * (t * (1 - t)) ^ s := by
        rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ (2 * s) * (t * (1 - t)) ^ s := by rw [sum_range_choose_half]
    _ = (4 * (t * (1 - t))) ^ s := by
        rw [show (2 : ℝ) ^ (2 * s) = (4 : ℝ) ^ s by rw [pow_mul]; norm_num, ← mul_pow]
    _ ≤ (80 / 81 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hquad s

private def invPolyBase (B delta : ℝ) : ℝ[X] :=
  let m := Nat.ceil (2 * B)
  let α := (3 * B) / (2 * (m : ℝ))
  let s := max 1 (Nat.ceil (81 * Real.log (2 / delta)))
  (majPoly s).comp (fejerPoly m α)

private def invPoly (B delta : ℝ) : ℝ[X] :=
  C (3 / (4 * B)) * (invPolyBase B delta).divX

private lemma invPolyBase_even (B delta : ℝ) :
    (invPolyBase B delta).comp (-X) = invPolyBase B delta := by
  dsimp only [invPolyBase]
  rw [Polynomial.comp_assoc, fejerPoly_even]

private lemma invPolyBase_eval_zero {B : ℝ} (hB : 1 ≤ B) (delta : ℝ) :
    (invPolyBase B delta).eval 0 = 0 := by
  dsimp only [invPolyBase]
  have hm1 : 1 ≤ Nat.ceil (2 * B) := by
    exact_mod_cast le_trans (by linarith : (1 : ℝ) ≤ 2 * B) (Nat.le_ceil (2 * B))
  rw [Polynomial.eval_comp, fejerPoly_eval_zero _ hm1, majPoly_eval_zero]

private lemma X_mul_invPolyBase_divX {B : ℝ} (hB : 1 ≤ B) (delta : ℝ) :
    X * (invPolyBase B delta).divX = invPolyBase B delta := by
  have h := Polynomial.X_mul_divX_add (invPolyBase B delta)
  have hc0 : (invPolyBase B delta).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, invPolyBase_eval_zero hB delta]
  simpa [hc0] using h

private lemma invPoly_odd_comp {B : ℝ} (hB : 1 ≤ B) (delta : ℝ) :
    (invPoly B delta).comp (-X) = -(invPoly B delta) := by
  have h1 : (X * (invPolyBase B delta).divX).comp (-X) = X * (invPolyBase B delta).divX := by
    rw [X_mul_invPolyBase_divX hB delta, invPolyBase_even]
  rw [Polynomial.mul_comp, Polynomial.X_comp] at h1
  have hneg : (-X : ℝ[X]) * ((invPolyBase B delta).divX).comp (-X) =
      (-X) * (-(invPolyBase B delta).divX) := by
    simpa [mul_neg] using h1
  have hdiv : ((invPolyBase B delta).divX).comp (-X) = -(invPolyBase B delta).divX :=
    mul_left_cancel₀ (neg_ne_zero.mpr Polynomial.X_ne_zero) hneg
  simp only [invPoly, Polynomial.mul_comp, Polynomial.C_comp, hdiv, mul_neg]

private lemma invPoly_hasParity {B : ℝ} (hB : 1 ≤ B) (delta : ℝ) :
    HasParity ((invPoly B delta).map Complex.ofRealHom) 1 := by
  unfold HasParity
  have hmap : ((invPoly B delta).map Complex.ofRealHom).comp (-X) =
      ((invPoly B delta).comp (-X)).map Complex.ofRealHom := by
    rw [show (-X : ℂ[X]) = (-X : ℝ[X]).map Complex.ofRealHom by simp]
    exact (Polynomial.map_comp Complex.ofRealHom _ _).symm
  rw [hmap, invPoly_odd_comp hB delta, Polynomial.map_neg]
  simp

private lemma invPoly_eval_eq {B : ℝ} (hB : 1 ≤ B) (delta : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (invPoly B delta).eval x = (3 / (4 * B * x)) * (invPolyBase B delta).eval x := by
  have hmul : X * invPoly B delta = C (3 / (4 * B)) * invPolyBase B delta := by
    calc X * invPoly B delta
        = C (3 / (4 * B)) * (X * (invPolyBase B delta).divX) := by
          simp only [invPoly]; ring
      _ = C (3 / (4 * B)) * invPolyBase B delta := by
          rw [X_mul_invPolyBase_divX hB delta]
  have heval := congrArg (Polynomial.eval x) hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at heval
  have hB0 : (B : ℝ) ≠ 0 := by linarith
  have heval' : x * (invPoly B delta).eval x * (4 * B) = 3 * (invPolyBase B delta).eval x := by
    calc x * (invPoly B delta).eval x * (4 * B)
        = (3 / (4 * B) * (invPolyBase B delta).eval x) * (4 * B) := by rw [heval]
      _ = 3 * (invPolyBase B delta).eval x := by field_simp [hB0]
  field_simp [hx, hB0]
  linarith

private lemma invPoly_eval_zero {B : ℝ} (hB : 1 ≤ B) (delta : ℝ) :
    (invPoly B delta).eval 0 = 0 := by
  have h := congrArg (Polynomial.eval 0) (invPoly_odd_comp hB delta)
  simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_zero] at h
  linarith

private lemma invPoly_bound_unit {B : ℝ} (hB : 1 ≤ B) {delta : ℝ} (_hδ0 : 0 < delta) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(invPoly B delta).eval x| ≤ 1 := by
  intro x hx
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  by_cases hx0 : x = 0
  · subst hx0; rw [invPoly_eval_zero hB delta, abs_zero]; norm_num
  have hB0 : (0 : ℝ) < B := by linarith
  let m := Nat.ceil (2 * B)
  let α := (3 * B) / (2 * (m : ℝ))
  let s := max 1 (Nat.ceil (81 * Real.log (2 / delta)))
  have hm_ge : 2 * B ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : 2 ≤ m := by exact_mod_cast le_trans (by linarith : (2 : ℝ) ≤ 2 * B) hm_ge
  have hm_pos : (0 : ℝ) < m := by positivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 3 / 4 := by
    dsimp [α]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hz : |α * x| ≤ 3 / 4 := by
    rw [abs_mul, abs_of_pos hα_pos]
    calc α * |x| ≤ α * 1 := mul_le_mul_of_nonneg_left hx_abs hα_pos.le
      _ ≤ 3 / 4 := by linarith
  have hfejer := fejerPoly_nonneg_le_one (by omega : 1 ≤ m) hz
  have hmaj := majPoly_eval_bounds s hfejer.1 hfejer.2
  have hev : (invPoly B delta).eval x = (3 / (4 * B * x)) * (majPoly s).eval ((fejerPoly m α).eval x) := by
    simpa [invPolyBase, Polynomial.eval_comp] using invPoly_eval_eq hB delta hx0
  rw [hev, abs_mul, abs_of_nonneg hmaj.1]
  have hdiv_abs : |3 / (4 * B * x)| = 3 / (4 * B * |x|) := by
    rw [abs_div, abs_of_pos (by norm_num), abs_mul, abs_mul, abs_of_pos (by norm_num),
      abs_of_pos hB0]
  rw [hdiv_abs]
  by_cases hcut : |x| ≤ 3 / (4 * B)
  · have hmarkov : (majPoly s).eval ((fejerPoly m α).eval x) ≤ 2 * (fejerPoly m α).eval x :=
      majPoly_markov_bound s hfejer.1 hfejer.2
    have hsmall : (fejerPoly m α).eval x ≤ (3 / 4) * (B * x) ^ 2 :=
      fejerPoly_small_bound hB hx_abs
    have hprod : 3 / (4 * B * |x|) * (majPoly s).eval ((fejerPoly m α).eval x) ≤
        3 / (4 * B * |x|) * (2 * ((3 / 4) * (B * x) ^ 2)) := by
      gcongr
      linarith
    have hsimp : 3 / (4 * B * |x|) * (2 * ((3 / 4) * (B * x) ^ 2)) = (9 / 8) * (B * |x|) := by
      have hxpos : 0 < |x| := abs_pos.mpr hx0
      rw [mul_pow, ← sq_abs x]
      field_simp [hB0.ne', hxpos.ne']
      ring
    rw [hsimp] at hprod
    have hBx : B * |x| ≤ 3 / 4 := by
      calc B * |x| ≤ B * (3 / (4 * B)) := mul_le_mul_of_nonneg_left hcut hB0.le
        _ = 3 / 4 := by field_simp [hB0.ne']
    linarith
  · push Not at hcut
    have hge : 3 / (4 * B) ≤ |x| := hcut.le
    have hdiv_le : 3 / (4 * B * |x|) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc 3 ≤ 4 * B * (3 / (4 * B)) := by field_simp [hB0.ne']; norm_num
        _ ≤ 4 * B * |x| := by gcongr
    calc 3 / (4 * B * |x|) * (majPoly s).eval ((fejerPoly m α).eval x)
        ≤ 1 * 1 := mul_le_mul hdiv_le hmaj.2.1 hmaj.1 zero_le_one
      _ = 1 := one_mul 1

private lemma invPoly_approx {B : ℝ} (hB : 1 ≤ B) {delta : ℝ} (hδ0 : 0 < delta) (hδ1 : delta < 1 / 2) :
    ∀ x ∈ Set.Icc (1 / B) 1, |(invPoly B delta).eval x - 3 / (4 * B * x)| ≤ (3 / 8) * delta := by
  intro x hx
  have hB0 : (0 : ℝ) < B := by linarith
  have hx_lo : 1 / B ≤ x := hx.1
  have hx_hi : x ≤ 1 := hx.2
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx_hi⟩
  let m := Nat.ceil (2 * B)
  let α := (3 * B) / (2 * (m : ℝ))
  let s := max 1 (Nat.ceil (81 * Real.log (2 / delta)))
  have hm_ge : 2 * B ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : 2 ≤ m := by exact_mod_cast le_trans (by linarith : (2 : ℝ) ≤ 2 * B) hm_ge
  have hm_pos : (0 : ℝ) < m := by positivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 3 / 4 := by
    dsimp [α]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hz : |α * x| ≤ 3 / 4 := by
    rw [abs_mul, abs_of_pos hα_pos]
    calc α * |x| ≤ α * 1 := mul_le_mul_of_nonneg_left hx_abs hα_pos.le
      _ ≤ 3 / 4 := by linarith
  have hfejer := fejerPoly_nonneg_le_one (by omega : 1 ≤ m) hz
  have hlarge : 1 - (fejerPoly m α).eval x ≤ 4 / (9 * (B * x) ^ 2) :=
    fejerPoly_large_bound hB hx_pos.ne' hx_abs
  have hBx_ge1 : 1 ≤ B * x := by
    calc 1 = B * (1 / B) := by field_simp [hB0.ne']
      _ ≤ B * x := mul_le_mul_of_nonneg_left hx_lo hB0.le
  have hBx_sq : 1 ≤ (B * x) ^ 2 := by nlinarith
  have hfejer_lo : 5 / 9 ≤ (fejerPoly m α).eval x := by
    have : 4 / (9 * (B * x) ^ 2) ≤ 4 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hmaj := majPoly_eval_bounds s hfejer.1 hfejer.2
  have htail : 1 - (majPoly s).eval ((fejerPoly m α).eval x) ≤ (80 / 81 : ℝ) ^ s :=
    majPoly_tail_bound s hfejer_lo hfejer.2
  have hexp_le : (80 / 81 : ℝ) ^ s ≤ delta / 2 := by
    have h1 : (80 / 81 : ℝ) ≤ Real.exp (-1 / 81) := by
      simpa [show (-1 / 81 : ℝ) + 1 = 80 / 81 by norm_num] using Real.add_one_le_exp (-1 / 81)
    have h2 : (80 / 81 : ℝ) ^ s ≤ Real.exp (-((s : ℝ) / 81)) := by
      calc (80 / 81 : ℝ) ^ s
          ≤ (Real.exp (-1 / 81)) ^ s := pow_le_pow_left₀ (by norm_num) h1 s
        _ = Real.exp ((s : ℝ) * (-1 / 81 : ℝ)) := (Real.exp_nat_mul (-1 / 81) s).symm
        _ = Real.exp (-((s : ℝ) / 81)) := by ring_nf
    have hs_ge : 81 * Real.log (2 / delta) ≤ (s : ℝ) := by
      calc 81 * Real.log (2 / delta) ≤ (Nat.ceil (81 * Real.log (2 / delta)) : ℝ) := Nat.le_ceil _
        _ ≤ (s : ℝ) := by exact_mod_cast le_max_right 1 _
    have hexp_arg : -((s : ℝ) / 81) ≤ Real.log (delta / 2) := by
      have hlog : Real.log (delta / 2) = -Real.log (2 / delta) := by
        rw [Real.log_div hδ0.ne' (by norm_num), Real.log_div (by norm_num) hδ0.ne']
        ring
      rw [hlog]
      linarith
    calc (80 / 81 : ℝ) ^ s
        ≤ Real.exp (-((s : ℝ) / 81)) := h2
      _ ≤ Real.exp (Real.log (delta / 2)) := Real.exp_le_exp.mpr hexp_arg
      _ = delta / 2 := Real.exp_log (by linarith)
  have hev : (invPoly B delta).eval x =
      (3 / (4 * B * x)) * (majPoly s).eval ((fejerPoly m α).eval x) := by
    simpa [invPolyBase, Polynomial.eval_comp] using invPoly_eval_eq hB delta hx_pos.ne'
  rw [hev]
  have hdiff_eq : (3 / (4 * B * x)) * (majPoly s).eval ((fejerPoly m α).eval x) - 3 / (4 * B * x) =
      -((3 / (4 * B * x)) * (1 - (majPoly s).eval ((fejerPoly m α).eval x))) := by ring
  rw [hdiff_eq, abs_neg, abs_mul, abs_of_pos (by positivity),
    abs_of_nonneg (sub_nonneg.mpr hmaj.2.1)]
  have hcoeff_le : 3 / (4 * B * x) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc 3 / (4 * B * x) * (1 - (majPoly s).eval ((fejerPoly m α).eval x))
      ≤ (3 / 4) * (delta / 2) := mul_le_mul hcoeff_le (htail.trans hexp_le)
        (sub_nonneg.mpr hmaj.2.1) (by norm_num)
    _ = (3 / 8) * delta := by ring

private lemma invPoly_ne_zero {B : ℝ} (hB : 1 ≤ B) {delta : ℝ} (hδ0 : 0 < delta) (hδ1 : delta < 1 / 2) :
    invPoly B delta ≠ 0 := by
  have hB0 : (0 : ℝ) < B := by linarith
  have hmem : (1 / B) ∈ Set.Icc (1 / B) 1 := ⟨le_rfl, div_le_one_of_le₀ hB (by positivity)⟩
  have happ := invPoly_approx hB hδ0 hδ1 (1 / B) hmem
  have h34 : 3 / (4 * B * (1 / B)) = 3 / 4 := by field_simp [hB0.ne']
  rw [h34] at happ
  have hpos : 0 < (invPoly B delta).eval (1 / B) := by
    have := (abs_sub_le_iff.mp happ).2
    linarith
  intro h0
  rw [h0, Polynomial.eval_zero] at hpos
  linarith

private lemma invPoly_odd_deg {B : ℝ} (hB : 1 ≤ B) {delta : ℝ} (hδ0 : 0 < delta) (hδ1 : delta < 1 / 2) :
    Odd (invPoly B delta).natDegree := by
  let p := invPoly B delta
  have hp0 : p ≠ 0 := invPoly_ne_zero hB hδ0 hδ1
  let d := p.natDegree
  have hcomp := congrArg (fun q : ℝ[X] => q.coeff d) (invPoly_odd_comp hB delta)
  have hlhs : (p.comp (-X)).coeff d = (-1 : ℝ) ^ d * p.coeff d := by
    rw [show (-X : ℝ[X]) = C (-1) * X by rw [C_neg, C_1, neg_mul, one_mul]]
    rw [Polynomial.comp_C_mul_X_coeff, mul_comm]
  have hrhs : (-p).coeff d = -p.coeff d := Polynomial.coeff_neg p d
  rw [hlhs, hrhs] at hcomp
  have hlead : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hneg1 : (-1 : ℝ) ^ d = -1 := by
    by_contra hne
    rcases Nat.even_or_odd d with hev | hodd
    · rw [hev.neg_one_pow] at hcomp
      exact hlead (by linarith)
    · exact hne hodd.neg_one_pow
  rcases Nat.even_or_odd d with hev | hodd
  · rw [hev.neg_one_pow] at hneg1; norm_num at hneg1
  · exact hodd

private lemma invPoly_deg_le {B : ℝ} (hB : 1 ≤ B) {delta : ℝ} (hδ0 : 0 < delta) (hδ1 : delta < 1 / 2) :
    ((invPoly B delta).natDegree : ℝ) ≤ 700 * B * Real.log (2 / delta) := by
  let m := Nat.ceil (2 * B)
  let α := (3 * B) / (2 * (m : ℝ))
  let s := max 1 (Nat.ceil (81 * Real.log (2 / delta)))
  have hlog2 : 0.693 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog4 : 1 < Real.log 4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have h2d : 4 < 2 / delta := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hlog_gt1 : 1 < Real.log (2 / delta) :=
    lt_trans hlog4 (Real.log_lt_log (by norm_num) h2d)
  have hm_pos : 1 ≤ m := by
    exact_mod_cast le_trans (by linarith : (1 : ℝ) ≤ 2 * B) (Nat.le_ceil (2 * B))
  have hm_sub_lt : ((m - 1 : ℕ) : ℝ) < 2 * B := by
    have hceil : (m : ℝ) < 2 * B + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Nat.cast_sub hm_pos]; push_cast; linarith
  have hs_le : (s : ℝ) ≤ 82 * Real.log (2 / delta) := by
    have hceil_lt : (Nat.ceil (81 * Real.log (2 / delta)) : ℝ) < 81 * Real.log (2 / delta) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h1_le : (1 : ℝ) ≤ 82 * Real.log (2 / delta) := by linarith
    have h2_le : (Nat.ceil (81 * Real.log (2 / delta)) : ℝ) ≤ 82 * Real.log (2 / delta) := by
      linarith
    dsimp [s]
    push_cast
    exact max_le h1_le h2_le
  have hdeg_base : (invPolyBase B delta).natDegree ≤ (2 * s + 1) * (2 * (m - 1)) := by
    dsimp only [invPolyBase]
    refine Polynomial.natDegree_comp_le.trans ?_
    exact Nat.mul_le_mul (majPoly_natDegree_le s) (fejerPoly_natDegree_le m α)
  have hdeg_inv : (invPoly B delta).natDegree ≤ (invPolyBase B delta).natDegree := by
    dsimp only [invPoly]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_divX_le
  have hdeg_real : ((invPoly B delta).natDegree : ℝ) ≤
      ((2 * s + 1 : ℕ) : ℝ) * ((2 * (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hdeg_inv.trans hdeg_base
  have h2s1_le : ((2 * s + 1 : ℕ) : ℝ) ≤ 165 * Real.log (2 / delta) := by
    push_cast
    linarith
  have h2m1_le : ((2 * (m - 1) : ℕ) : ℝ) ≤ 4 * B := by
    push_cast
    linarith
  calc ((invPoly B delta).natDegree : ℝ)
      ≤ ((2 * s + 1 : ℕ) : ℝ) * ((2 * (m - 1) : ℕ) : ℝ) := hdeg_real
    _ ≤ (165 * Real.log (2 / delta)) * (4 * B) :=
        mul_le_mul h2s1_le h2m1_le (by positivity) (by positivity)
    _ = 660 * B * Real.log (2 / delta) := by ring
    _ ≤ 700 * B * Real.log (2 / delta) := by
        have : 0 ≤ B * Real.log (2 / delta) := by positivity
        linarith

/-! ## Section 3: Uniform QSVT Circuit Compilation and SVD Inversion Bound -/

private def H_fin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ);
    ((Real.sqrt 2)⁻¹ : ℂ), -((Real.sqrt 2)⁻¹ : ℂ)]

private lemma H_fin2_mem_unitary : H_fin2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [H_fin2, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.conj_ofReal,
      ← two_mul] <;>
    field_simp <;> simp [h2]

private def e_reg (a n : ℕ) : Qubits (a + 1) × Fin n ≃ Fin 2 × (Qubits a × Fin n) where
  toFun p := (if p.1 0 then (1 : Fin 2) else 0, (Fin.tail p.1, p.2))
  invFun q := (Fin.cons (decide (q.1 = 1)) q.2.1, q.2.2)
  left_inv p := by
    rcases p with ⟨v, i⟩
    refine Prod.ext ?_ rfl
    have hb : decide ((if v 0 then (1 : Fin 2) else 0) = 1) = v 0 := by
      cases v 0 <;> decide
    dsimp only
    rw [hb]
    exact Fin.cons_self_tail v
  right_inv q := by
    rcases q with ⟨b, z, i⟩
    fin_cases b <;> simp [Fin.cons_zero, Fin.tail_cons]

private lemma e_reg_zeroAnc (a n : ℕ) (i : Fin n) :
    e_reg a n (zeroAnc (a + 1), i) = (0, (zeroAnc a, i)) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j; rfl

private def layout_q (a n : ℕ) : Qubits (a + 1) × Fin n ≃ BlockSlot a n 0 × Fin 2 :=
  (e_reg a n).trans (Equiv.prodComm (Fin 2) (Qubits a × Fin n))

private def liftReg (a n : ℕ) (A : Matrix (Fin 2 × (Qubits a × Fin n)) (Fin 2 × (Qubits a × Fin n)) ℂ) :
    Matrix (Qubits (a + 1) × Fin n) (Qubits (a + 1) × Fin n) ℂ :=
  A.submatrix (e_reg a n) (e_reg a n)

private lemma liftReg_mul (a n : ℕ)
    (A B : Matrix (Fin 2 × (Qubits a × Fin n)) (Fin 2 × (Qubits a × Fin n)) ℂ) :
    liftReg a n A * liftReg a n B = liftReg a n (A * B) :=
  Matrix.submatrix_mul_equiv A B (e_reg a n) (e_reg a n) (e_reg a n)

private lemma liftReg_one (a n : ℕ) :
    liftReg a n (1 : Matrix (Fin 2 × (Qubits a × Fin n)) (Fin 2 × (Qubits a × Fin n)) ℂ) = 1 :=
  Matrix.submatrix_one_equiv (e_reg a n)

private def ProjMat (a n : ℕ) : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ :=
  Matrix.diagonal fun p => if p.1 = zeroAnc a then 1 else 0

private lemma ProjMat_isStarProj (a n : ℕ) : IsStarProjection (ProjMat a n) := by
  refine ⟨?_, ?_⟩
  · change ProjMat a n * ProjMat a n = ProjMat a n
    rw [ProjMat, Matrix.diagonal_mul_diagonal]
    congr 1
    ext p
    by_cases hp : p.1 = zeroAnc a <;> simp [hp]
  · change star (ProjMat a n) = ProjMat a n
    ext p q
    by_cases hpq : p = q
    · subst hpq; by_cases hp : p.1 = zeroAnc a <;> simp [ProjMat, Matrix.star_apply, hp]
    · simp [ProjMat, Matrix.star_apply, hpq, Ne.symm hpq]

private lemma ProjMat_trace (a n : ℕ) : (ProjMat a n).trace = (n : ℂ) := by
  simp only [ProjMat, Matrix.trace_diagonal, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (zeroAnc a)]
  · simp
  · intro z _ hz
    exact Finset.sum_eq_zero fun i _ => by simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma phaseRefl_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ℝ) {Proj : Matrix ι ι ℂ} (hProj : IsStarProjection Proj) :
    phaseRefl φ Proj ∈ Matrix.unitaryGroup ι ℂ := by
  have hidem : Proj * Proj = Proj := hProj.isIdempotentElem
  have hself : star Proj = Proj := hProj.isSelfAdjoint
  have hstar : star (phaseRefl φ Proj) = phaseRefl (-φ) Proj := by
    unfold phaseRefl
    rw [star_add, star_smul, star_smul, hself, star_sub, star_one, hself]
    have he1 : star (Complex.exp ((φ : ℂ) * Complex.I)) = Complex.exp ((-(φ : ℂ)) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    have he2 : star (Complex.exp (-((φ : ℂ) * Complex.I))) = Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    rw [he1, he2]
    simp [Complex.ofReal_neg, neg_mul]
  rw [Matrix.mem_unitaryGroup_iff, hstar]
  unfold phaseRefl
  have h1p : Proj * (1 - Proj) = 0 := by rw [mul_sub, mul_one, hidem, sub_self]
  have hp1 : (1 - Proj) * Proj = 0 := by rw [sub_mul, one_mul, hidem, sub_self]
  have h11 : (1 - Proj) * (1 - Proj) = 1 - Proj := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, hidem]
    abel
  have hexp1 : Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-((φ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp2 : Complex.exp (-((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Complex.ofReal_neg, neg_mul,
    neg_neg, hidem, h1p, hp1, h11, smul_zero, add_zero, zero_add, smul_smul, hexp1, hexp2,
    one_smul, add_sub_cancel]

private lemma ctrlSel_apply {ι : Type*} (V W : Matrix ι ι ℂ) (a b : Fin 2) (x y : ι) :
    ctrlSel V W (a, x) (b, y) = if a = b then (if a = 0 then V x y else W x y) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [ctrlSel, Matrix.single]

private lemma ctrlSel_mul {ι : Type*} [Fintype ι] (V₁ W₁ V₂ W₂ : Matrix ι ι ℂ) :
    ctrlSel V₁ W₁ * ctrlSel V₂ W₂ = ctrlSel (V₁ * V₂) (W₁ * W₂) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b
  · simp [ctrlSel_apply, Matrix.mul_apply]
  · simp [ctrlSel_apply]
  · simp [ctrlSel_apply]
  · simp [ctrlSel_apply, Matrix.mul_apply]

private lemma ctrlSel_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ctrlSel V W ∈ Matrix.unitaryGroup (Fin 2 × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hV hW ⊢
  have hstar : star (ctrlSel V W) = ctrlSel (star V) (star W) := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [Matrix.star_apply, ctrlSel_apply]
    fin_cases a <;> fin_cases b <;> simp
  rw [hstar, ctrlSel_mul, hV, hW]
  ext ⟨a, x⟩ ⟨b, y⟩
  fin_cases a <;> fin_cases b <;> simp [ctrlSel_apply, Matrix.one_apply]

private noncomputable def H_anc (a n : ℕ) :
    Matrix (Qubits (a + 1) × Fin n) (Qubits (a + 1) × Fin n) ℂ :=
  liftReg a n (Matrix.kronecker H_fin2 (1 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ))

private lemma H_anc_mem_unitary (a n : ℕ) :
    H_anc a n ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ :=
  submatrix_mem_unitary (e_reg a n)
    (Matrix.kronecker_mem_unitary H_fin2_mem_unitary (one_mem _))

private lemma query_ctrlSel_eq {a n : ℕ}
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) (adj : Bool) :
    FiniteOracleStep.mat O
        (FiniteOracleStep.query (J := BlockSlot a n) (allowControl := fun _ => true)
          0 adj 2 (layout_q a n)) =
      liftReg a n (ctrlSel (if adj then star (O 0) else O 0) (if adj then star (O 0) else O 0)) := by
  ext p q
  simp only [FiniteOracleStep.mat, liftReg, Matrix.submatrix_apply]
  rcases hpe : e_reg a n p with ⟨b₁, x₁⟩
  rcases hqe : e_reg a n q with ⟨b₂, x₂⟩
  have hpL : layout_q a n p = (x₁, b₁) := by simp [layout_q, hpe]
  have hqL : layout_q a n q = (x₂, b₂) := by simp [layout_q, hqe]
  rw [hpL, hqL]
  change (if adj then star (O 0) else O 0) x₁ x₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) b₁ b₂ =
    ctrlSel (if adj then star (O 0) else O 0) (if adj then star (O 0) else O 0) (b₁, x₁) (b₂, x₂)
  fin_cases b₁ <;> fin_cases b₂ <;> simp [ctrlSel_apply]

private noncomputable def qspBody (a n d : ℕ) (Φ : Fin d → ℝ) :
    ℕ → FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n)
  | 0 => []
  | k + 1 =>
      if hk : k < d then
        let j : Fin d := ⟨d - 1 - k, by omega⟩
        let adj : Bool := decide ((d - 1 - j.val) % 2 = 0)
        let P := ProjMat a n
        let ph := liftReg a n (ctrlSel (phaseRefl (Φ j) P) (phaseRefl (-Φ j) P))
        have hph : ph ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ :=
          submatrix_mem_unitary (e_reg a n)
            (ctrlSel_mem_unitary
              (phaseRefl_mem_unitary (Φ j) (ProjMat_isStarProj a n))
              (phaseRefl_mem_unitary (-Φ j) (ProjMat_isStarProj a n)))
        qspBody a n d Φ k ++
          [ FiniteOracleStep.query 0 adj 2 (layout_q a n),
            FiniteOracleStep.known ⟨ph, hph⟩ ]
      else qspBody a n d Φ k

private lemma qspBody_queryCount (a n d : ℕ) (Φ : Fin d → ℝ) (k : ℕ) (hk : k ≤ d) :
    (qspBody a n d Φ k).queryCount 0 = k := by
  induction k with
  | zero => simp [qspBody, FiniteOracleCircuit.queryCount]
  | succ k ih =>
      have hklt : k < d := by omega
      rw [qspBody, dif_pos hklt, FiniteOracleCircuit.queryCount, List.countP_append,
        List.countP_cons, List.countP_cons, List.countP_nil]
      change (qspBody a n d Φ k).queryCount 0 +
          ((if true = true then 1 else 0) + ((if false = true then 1 else 0) + 0)) = k + 1
      rw [ih (by omega)]
      simp

private lemma list_drop_sub_succ {α : Type*} (L : List α) {k : ℕ} (hk : k < L.length) :
    L.drop (L.length - (k + 1)) = L[L.length - 1 - k] :: L.drop (L.length - k) := by
  have hi : L.length - (k + 1) < L.length := by omega
  have h1 : L.length - (k + 1) = L.length - 1 - k := by omega
  have h2 : L.length - (k + 1) + 1 = L.length - k := by omega
  calc
    L.drop (L.length - (k + 1))
        = L[L.length - (k + 1)] :: L.drop (L.length - (k + 1) + 1) :=
            (List.getElem_cons_drop hi).symm
    _ = L[L.length - 1 - k] :: L.drop (L.length - k) := by
        congr 1
        · simp [h1]
        · rw [h2]

private lemma qspBody_unitary (a n d : ℕ) (Φ : Fin d → ℝ)
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) (k : ℕ) (hk : k ≤ d) :
    let U := (O 0)ᴴ
    let P := ProjMat a n
    let L1 := List.ofFn fun j : Fin d =>
      if (d - 1 - j.val) % 2 = 0 then phaseRefl (Φ j) P * U else phaseRefl (Φ j) P * Uᴴ
    let L2 := List.ofFn fun j : Fin d =>
      if (d - 1 - j.val) % 2 = 0 then phaseRefl (-Φ j) P * U else phaseRefl (-Φ j) P * Uᴴ
    (qspBody a n d Φ k).unitary O =
      liftReg a n (ctrlSel (L1.drop (d - k)).prod (L2.drop (d - k)).prod) := by
  intro U P L1 L2
  induction k with
  | zero =>
      simp only [qspBody, FiniteOracleCircuit.unitary, List.map_nil, List.reverse_nil,
        List.prod_nil, Nat.sub_zero]
      have hlen1 : L1.length = d := List.length_ofFn
      have hlen2 : L2.length = d := List.length_ofFn
      have hdrop1 : L1.drop d = [] := by rw [← hlen1, List.drop_length]
      have hdrop2 : L2.drop d = [] := by rw [← hlen2, List.drop_length]
      rw [hdrop1, hdrop2, List.prod_nil]
      rw [show ctrlSel (1 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) 1 = 1 from by
        ext ⟨a, x⟩ ⟨b, y⟩; fin_cases a <;> fin_cases b <;> simp [ctrlSel_apply, Matrix.one_apply]]
      exact (liftReg_one a n).symm
  | succ k ih =>
      have hklt : k < d := by omega
      have hunit_append : ∀ c₁ c₂ : FiniteOracleCircuit (BlockSlot a n) (fun _ => true)
          (Qubits (a + 1) × Fin n),
          (c₁ ++ c₂).unitary O = c₂.unitary O * c₁.unitary O := by
        intro c₁ c₂
        simp only [FiniteOracleCircuit.unitary, List.map_append, List.reverse_append,
          List.prod_append]
      rw [qspBody, dif_pos hklt, hunit_append, ih hklt.le]
      have hstep : FiniteOracleCircuit.unitary
          ([FiniteOracleStep.query (J := BlockSlot a n) (allowControl := fun _ => true)
            0 (decide ((d - 1 - (d - 1 - k)) % 2 = 0)) 2 (layout_q a n),
            FiniteOracleStep.known ⟨liftReg a n (ctrlSel (phaseRefl (Φ ⟨d - 1 - k, by omega⟩) P)
              (phaseRefl (-Φ ⟨d - 1 - k, by omega⟩) P)),
              submatrix_mem_unitary (e_reg a n) (ctrlSel_mem_unitary
                (phaseRefl_mem_unitary _ (ProjMat_isStarProj a n))
                (phaseRefl_mem_unitary _ (ProjMat_isStarProj a n)))⟩] :
            FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n)) O =
          liftReg a n (ctrlSel (L1[d - 1 - k]'(by simp [L1]; omega))
            (L2[d - 1 - k]'(by simp [L2]; omega))) := by
        simp only [FiniteOracleCircuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil,
          mul_one]
        change FiniteOracleStep.mat O (FiniteOracleStep.known _) *
            FiniteOracleStep.mat O (FiniteOracleStep.query _ _ _ _) = _
        rw [query_ctrlSel_eq]
        simp only [FiniteOracleStep.mat, liftReg_mul, ctrlSel_mul]
        congr 1
        have hlen1 : L1.length = d := List.length_ofFn
        have hget1 : L1[d - 1 - k]'(by rw [hlen1]; omega) =
            if (d - 1 - (d - 1 - k)) % 2 = 0 then phaseRefl (Φ ⟨d - 1 - k, by omega⟩) P * U
            else phaseRefl (Φ ⟨d - 1 - k, by omega⟩) P * Uᴴ := by
          simp [L1]
        have hget2 : L2[d - 1 - k]'(by simp [L2]; omega) =
            if (d - 1 - (d - 1 - k)) % 2 = 0 then phaseRefl (-Φ ⟨d - 1 - k, by omega⟩) P * U
            else phaseRefl (-Φ ⟨d - 1 - k, by omega⟩) P * Uᴴ := by
          simp [L2]
        rw [hget1, hget2]
        by_cases hpar : (d - 1 - (d - 1 - k)) % 2 = 0
        · simp [hpar, U, Matrix.star_eq_conjTranspose]
        · simp [hpar, U]
      rw [hstep, liftReg_mul, ctrlSel_mul]
      have hdrop1 : L1.drop (d - (k + 1)) =
          L1[d - 1 - k]'(by simp [L1]; omega) :: L1.drop (d - k) := by
        have hlen1 : L1.length = d := List.length_ofFn
        simpa [hlen1] using list_drop_sub_succ L1 (by rw [hlen1]; exact hklt)
      have hdrop2 : L2.drop (d - (k + 1)) =
          L2[d - 1 - k]'(by simp [L2]; omega) :: L2.drop (d - k) := by
        have hlen2 : L2.length = d := List.length_ofFn
        simpa [hlen2] using list_drop_sub_succ L2 (by rw [hlen2]; exact hklt)
      rw [hdrop1, hdrop2, List.prod_cons, List.prod_cons]

private noncomputable def qspCircuit (a n d : ℕ) (Φ : Fin d → ℝ) :
    FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n) :=
  [FiniteOracleStep.known ⟨H_anc a n, H_anc_mem_unitary a n⟩] ++
    qspBody a n d Φ d ++
    [FiniteOracleStep.known ⟨H_anc a n, H_anc_mem_unitary a n⟩]

private lemma qspCircuit_queryCount (a n d : ℕ) (Φ : Fin d → ℝ) :
    (qspCircuit a n d Φ).queryCount 0 = d := by
  simp only [qspCircuit, FiniteOracleCircuit.queryCount, List.countP_append,
    List.countP_cons, List.countP_nil]
  change 0 + (qspBody a n d Φ d).queryCount 0 + 0 = d
  rw [qspBody_queryCount a n d Φ d le_rfl]
  simp

private lemma qspCircuit_blockOf (a n d : ℕ) (Φ : Fin d → ℝ)
    (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ) :
    let U := (O 0)ᴴ
    let P := ProjMat a n
    blockOf (zeroAnc (a + 1)) ((qspCircuit a n d Φ).unitary O) =
      Matrix.of fun i j =>
        ((1 / 2 : ℂ) • (P * altPhaseSeq U P P Φ * P + P * altPhaseSeq U P P (-Φ) * P))
          (zeroAnc a, i) (zeroAnc a, j) := by
  intro U P
  have hunit_append : ∀ c₁ c₂ : FiniteOracleCircuit (BlockSlot a n) (fun _ => true)
      (Qubits (a + 1) × Fin n),
      (c₁ ++ c₂).unitary O = c₂.unitary O * c₁.unitary O := by
    intro c₁ c₂
    simp only [FiniteOracleCircuit.unitary, List.map_append, List.reverse_append, List.prod_append]
  have hbody := qspBody_unitary a n d Φ O d le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hbody
  let H1 : Matrix (Fin 2 × (Qubits a × Fin n)) (Fin 2 × (Qubits a × Fin n)) ℂ :=
    Matrix.kronecker H_fin2 (1 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ)
  have hc : (qspCircuit a n d Φ).unitary O =
      liftReg a n (H1 * ctrlSel (altPhaseSeq U P P Φ) (altPhaseSeq U P P (-Φ)) * H1) := by
    rw [qspCircuit, hunit_append, hunit_append]
    have hknown : FiniteOracleCircuit.unitary
        ([FiniteOracleStep.known (J := BlockSlot a n) (allowControl := fun _ => true)
        ⟨H_anc a n, H_anc_mem_unitary a n⟩] :
        FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits (a + 1) × Fin n)) O =
        H_anc a n := by
      simp [FiniteOracleCircuit.unitary, FiniteOracleStep.mat]
    rw [hknown, hbody]
    change liftReg a n H1 *
        (liftReg a n (ctrlSel (altPhaseSeq U P P Φ) (altPhaseSeq U P P (-Φ))) *
          liftReg a n H1) = _
    rw [liftReg_mul, liftReg_mul, mul_assoc]
  rw [hc]
  ext i j
  simp only [blockOf, Matrix.of_apply, liftReg, Matrix.submatrix_apply, e_reg_zeroAnc,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hsand : ∀ V W : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ,
      ∀ x y : Qubits a × Fin n,
      (H1 * ctrlSel V W * H1) (0, x) (0, y) = (1 / 2 : ℂ) * (V x y + W x y) := by
    intro V W x y
    have hH1 : ∀ p q : Fin 2, ∀ u v : Qubits a × Fin n,
        H1 (p, u) (q, v) = H_fin2 p q * (if u = v then 1 else 0) :=
      fun p q u v => by simp [H1, Matrix.one_apply]
    rw [Matrix.mul_apply]
    have hsum1 : ∑ p : Fin 2 × (Qubits a × Fin n),
        (H1 * ctrlSel V W) (0, x) p * H1 p (0, y) =
        (H1 * ctrlSel V W) (0, x) (0, y) * ((Real.sqrt 2)⁻¹ : ℂ) +
          (H1 * ctrlSel V W) (0, x) (1, y) * ((Real.sqrt 2)⁻¹ : ℂ) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [hH1]
      have hz0 : ∑ z : Qubits a × Fin n,
          (H1 * ctrlSel V W) (0, x) (0, z) * (H_fin2 0 0 * (if z = y then 1 else 0)) =
          (H1 * ctrlSel V W) (0, x) (0, y) * ((Real.sqrt 2)⁻¹ : ℂ) := by
        rw [Finset.sum_eq_single y]
        · simp [H_fin2]
        · intro z _ hzy; simp [hzy]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hz1 : ∑ z : Qubits a × Fin n,
          (H1 * ctrlSel V W) (0, x) (1, z) * (H_fin2 1 0 * (if z = y then 1 else 0)) =
          (H1 * ctrlSel V W) (0, x) (1, y) * ((Real.sqrt 2)⁻¹ : ℂ) := by
        rw [Finset.sum_eq_single y]
        · simp [H_fin2]
        · intro z _ hzy; simp [hzy]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      exact congrArg₂ (· + ·) hz0 hz1
    have hl0 : (H1 * ctrlSel V W) (0, x) (0, y) = ((Real.sqrt 2)⁻¹ : ℂ) * V x y := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [hH1, ctrlSel_apply, H_fin2]
    have hl1 : (H1 * ctrlSel V W) (0, x) (1, y) = ((Real.sqrt 2)⁻¹ : ℂ) * W x y := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [hH1, ctrlSel_apply, H_fin2]
    rw [hsum1, hl0, hl1]
    have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hne]
      try rw [← sq]
      rw [hsq]
    calc ((Real.sqrt 2)⁻¹ : ℂ) * V x y * ((Real.sqrt 2)⁻¹ : ℂ) +
          ((Real.sqrt 2)⁻¹ : ℂ) * W x y * ((Real.sqrt 2)⁻¹ : ℂ)
        = (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) * (V x y + W x y) := by ring
      _ = (1 / 2 : ℂ) * (V x y + W x y) := by rw [h2]
  have hproj : ∀ A : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ,
      (P * A * P) (zeroAnc a, i) (zeroAnc a, j) = A (zeroAnc a, i) (zeroAnc a, j) := by
    intro A
    simp only [P, ProjMat, Matrix.mul_diagonal, Matrix.diagonal_mul, if_true]
    ring
  rw [hsand, hproj, hproj]

private lemma qspRefl_neg_eval {d : ℕ} (Φ : Fin d → ℝ) (P : ℂ[X])
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspRefl Φ x 0 0 = P.eval (x : ℂ)) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspRefl (-Φ) x 0 0 = (P.map (starRingEnd ℂ)).eval (x : ℂ) := by
  intro x hx
  have hmat : qspRefl (-Φ) x = (qspRefl Φ x).map (starRingEnd ℂ) := by
    have hprod : ∀ L : List (Matrix (Fin 2) (Fin 2) ℂ),
        (L.map (fun M => M.map (starRingEnd ℂ))).prod = L.prod.map (starRingEnd ℂ) := by
      intro L
      induction L with
      | nil =>
          ext a b; fin_cases a <;> fin_cases b <;> simp
      | cons M L ih =>
          rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
          ext a b
          simp [Matrix.mul_apply, map_mul]
    have hfac : ∀ j : Fin d,
        qspZ ((-Φ) j) * reflR x = (qspZ (Φ j) * reflR x).map (starRingEnd ℂ) := by
      intro j
      have hz : qspZ (-Φ j) = (qspZ (Φ j)).map (starRingEnd ℂ) := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [qspZ, ← Complex.exp_conj, Complex.conj_ofReal]
      have hr : reflR x = (reflR x).map (starRingEnd ℂ) := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [reflR, Complex.conj_ofReal]
      rw [Pi.neg_apply, hz]
      conv_lhs => rw [hr]
      ext a b
      simp [Matrix.mul_apply, map_mul]
    simp only [qspRefl]
    have hlist : (List.ofFn fun j : Fin d => qspZ ((-Φ) j) * reflR x) =
        (List.ofFn fun j : Fin d => qspZ (Φ j) * reflR x).map (fun M => M.map (starRingEnd ℂ)) := by
      rw [List.map_ofFn]
      congr 1; funext j; exact hfac j
    rw [hlist, hprod]
  rw [hmat, Matrix.map_apply, hΦ x hx]
  have hconj : (P.map (starRingEnd ℂ)).eval (x : ℂ) = starRingEnd ℂ (P.eval (x : ℂ)) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
    have hdeg : (P.map (starRingEnd ℂ)).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
    rw [Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hdeg 1))
        (fun k _ hk => by
          have hkgt : (P.map (starRingEnd ℂ)).natDegree < k := by
            rw [Finset.mem_range] at hk; omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt])]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.coeff_map, Complex.conj_ofReal]
  exact hconj.symm

private lemma svtOdd_rePart_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U Proj Projt : Matrix ι ι ℂ} (S : ProjUnitarySVD U Proj Projt)
    (P : ℂ[X]) (PR : ℝ[X]) (hre : RePartEq P PR) :
    (1 / 2 : ℂ) • (svtOdd (fun x => P.eval (x : ℂ)) S +
        svtOdd (fun x => (P.map (starRingEnd ℂ)).eval (x : ℂ)) S) =
      svtOdd (fun x : ℝ => ((PR.eval x : ℝ) : ℂ)) S := by
  have hpt : ∀ x : ℝ, (1 / 2 : ℂ) * (P.eval (x : ℂ) + (P.map (starRingEnd ℂ)).eval (x : ℂ)) =
      ((PR.eval x : ℝ) : ℂ) := by
    intro x
    have hconj : (P.map (starRingEnd ℂ)).eval (x : ℂ) = starRingEnd ℂ (P.eval (x : ℂ)) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
      have hdeg : (P.map (starRingEnd ℂ)).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
      rw [Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hdeg 1))
          (fun k _ hk => by
            have hkgt : (P.map (starRingEnd ℂ)).natDegree < k := by
              rw [Finset.mem_range] at hk; omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt])]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.coeff_map, Complex.conj_ofReal]
    rw [hconj, Complex.add_conj]
    have hre_eval : (P.eval (x : ℂ)).re = PR.eval x := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Complex.re_sum]
      rw [Finset.sum_subset (Finset.range_mono (by omega : P.natDegree + 1 ≤ max P.natDegree PR.natDegree + 1))
          (fun k _ hk => by
            have hkgt : P.natDegree < k := by
              rw [Finset.mem_range] at hk; omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt])]
      rw [Finset.sum_subset (Finset.range_mono (by omega : PR.natDegree + 1 ≤ max P.natDegree PR.natDegree + 1))
          (fun k _ hk => by
            have hkgt : PR.natDegree < k := by
              rw [Finset.mem_range] at hk; omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt])]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, hre k]
    rw [hre_eval]
    push_cast; ring
  simp only [svtOdd, ← Finset.sum_add_distrib, Finset.smul_sum, ← add_smul, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpt (S.ς i)]

private lemma svd_trace_dim {a n : ℕ} {U : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ}
    (S : ProjUnitarySVD U (ProjMat a n) (ProjMat a n)) :
    S.d = n ∧ S.dt = n := by
  have htr_vec : ∀ v : Qubits a × Fin n → ℂ,
      (Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ v := by
    intro v
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, mul_comm]
  have hd_cast : (S.d : ℂ) = (n : ℂ) := by
    have h := congrArg Matrix.trace S.span_ψ
    rw [ProjMat_trace, Matrix.trace_sum] at h
    have hsum : ∑ i : Fin S.d, (Matrix.vecMulVec (S.ψ i) (star (S.ψ i))).trace = (S.d : ℂ) := by
      simp_rw [htr_vec, fun i => S.orthonormal_ψ i i, if_true, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum] at h
    exact h.symm
  have hdt_cast : (S.dt : ℂ) = (n : ℂ) := by
    have h := congrArg Matrix.trace S.span_ψt
    rw [ProjMat_trace, Matrix.trace_sum] at h
    have hsum : ∑ i : Fin S.dt, (Matrix.vecMulVec (S.ψt i) (star (S.ψt i))).trace = (S.dt : ℂ) := by
      simp_rw [htr_vec, fun i => S.orthonormal_ψt i i, if_true, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum] at h
    exact h.symm
  exact ⟨Nat.cast_injective hd_cast, Nat.cast_injective hdt_cast⟩

private lemma vecMulVec_mulVec {ι : Type*} [Fintype ι] (v w x : ι → ℂ) :
    Matrix.vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  ext p
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma svd_vecs_support_zeroAnc {a n : ℕ} {U : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ}
    (S : ProjUnitarySVD U (ProjMat a n) (ProjMat a n)) :
    (∀ (i : Fin S.d) (p : Qubits a × Fin n), p.1 ≠ zeroAnc a → S.ψ i p = 0) ∧
      (∀ (i : Fin S.dt) (p : Qubits a × Fin n), p.1 ≠ zeroAnc a → S.ψt i p = 0) := by
  constructor
  · intro i p hp
    have h1 : ProjMat a n *ᵥ S.ψ i = S.ψ i := by
      conv_lhs => arg 1; rw [S.span_ψ]
      rw [Matrix.sum_mulVec]
      simp_rw [vecMulVec_mulVec, fun k => S.orthonormal_ψ k i]
      simp
    have h2 := congrFun h1 p
    simpa [ProjMat, Matrix.mulVec_diagonal, hp] using h2.symm
  · intro i p hp
    have h1 : ProjMat a n *ᵥ S.ψt i = S.ψt i := by
      conv_lhs => arg 1; rw [S.span_ψt]
      rw [Matrix.sum_mulVec]
      simp_rw [vecMulVec_mulVec, fun k => S.orthonormal_ψt k i]
      simp
    have h2 := congrFun h1 p
    simpa [ProjMat, Matrix.mulVec_diagonal, hp] using h2.symm

/-! ## Section 4: Main Block Inversion Theorem -/

theorem block_inversion_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ (a n : ℕ) (B delta : ℝ), 1 ≤ B → 0 < delta → delta < 1 / 2 →
      ∃ (a' : ℕ) (c : FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits a' × Fin n)),
        (c.queryCount 0 : ℝ) ≤ C * B * Real.log (2 / delta) ∧
        ∀ (M : Matrix (Fin n) (Fin n) ℂ)
          (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ),
          IsUnit M → specNorm M⁻¹ ≤ B → IsBlockEncoding (zeroAnc a) (O 0) 1 0 M →
          IsBlockEncoding (zeroAnc a') (c.unitary O) 1 delta (((3 / (4 * B) : ℝ) : ℂ) • M⁻¹) := by
  refine ⟨700, by norm_num, fun a n B delta hB hδ0 hδ1 => ?_⟩
  have hlog2 : 0.693 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog4 : 1 < Real.log 4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog_pos : 0 < Real.log (2 / delta) := by
    have : 4 < 2 / delta := by rw [lt_div_iff₀ hδ0]; linarith
    linarith [Real.log_lt_log (by norm_num) this]
  cases n with
  | zero =>
      refine ⟨a, [], ?_, fun M O _ _ _ => ?_⟩
      · simp only [FiniteOracleCircuit.queryCount, List.countP_nil, Nat.cast_zero]
        positivity
      · refine ⟨one_mem _, ?_⟩
        have hz : ((1 : ℂ) • (Matrix.of fun i j : Fin 0 =>
            (FiniteOracleCircuit.unitary ([] : FiniteOracleCircuit (BlockSlot a 0) (fun _ => true)
              (Qubits a × Fin 0)) O) (zeroAnc a, i) (zeroAnc a, j)) -
            ((3 / (4 * B) : ℝ) : ℂ) • M⁻¹) = 0 := Subsingleton.elim _ _
        simp only [Complex.ofReal_one, hz]
        change specNorm (0 : Matrix (Fin 0) (Fin 0) ℂ) ≤ delta
        rw [specNorm_eq_norm, norm_zero]
        exact hδ0.le
  | succ n' =>
      let n := n' + 1
      let PR := invPoly B delta
      let d := PR.natDegree
      have hodd : Odd d := invPoly_odd_deg hB hδ0 hδ1
      have hd1 : 1 ≤ d := hodd.pos
      have hpar : QAlgorithms.HasParity (PR.map Complex.ofRealHom) d := by
        simpa [d, HasParity, hodd.neg_one_pow] using invPoly_hasParity hB delta
      have hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |PR.eval x| ≤ 1 := invPoly_bound_unit hB hδ0
      obtain ⟨P, hre, hcor8⟩ := corollary_10 d hd1 PR rfl hpar hbd
      obtain ⟨Φ, hΦ, _, _⟩ := corollary_8 d hd1 P hcor8
      refine ⟨a + 1, qspCircuit a n d Φ, ?_, fun M O hM hMinv hBE => ?_⟩
      · rw [qspCircuit_queryCount]
        exact invPoly_deg_le hB hδ0 hδ1
      · have hc_unit : (qspCircuit a n d Φ).unitary O ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
          have hO0 : O 0 ∈ Matrix.unitaryGroup (BlockSlot a n 0) ℂ := hBE.1
          have hstep : ∀ s ∈ qspCircuit a n d Φ,
              FiniteOracleStep.mat O s ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
            intro s _
            rcases s with U0 | ⟨k, adj, w, lay⟩ | ⟨k, _, adj, w, lay⟩
            · exact U0.2
            · have hk0 : k = 0 := Fin.fin_one_eq_zero k
              subst hk0
              have hbase : (if adj then star (O 0) else O 0) ∈
                  Matrix.unitaryGroup (BlockSlot a n 0) ℂ := by
                cases adj
                · exact hO0
                · exact Unitary.star_mem hO0
              exact submatrix_mem_unitary lay (Matrix.kronecker_mem_unitary hbase (one_mem _))
            · have hk0 : k = 0 := Fin.fin_one_eq_zero k
              subst hk0
              have hbase : (if adj then star (O 0) else O 0) ∈
                  Matrix.unitaryGroup (BlockSlot a n 0) ℂ := by
                cases adj
                · exact hO0
                · exact Unitary.star_mem hO0
              have hctrl : controlled (Matrix.kronecker (if adj then star (O 0) else O 0)
                  (1 : Matrix (Fin w) (Fin w) ℂ)) ∈
                  Matrix.unitaryGroup (Bool × (BlockSlot a n 0 × Fin w)) ℂ := by
                have hkron := Matrix.kronecker_mem_unitary hbase
                  (one_mem _ : (1 : Matrix (Fin w) (Fin w) ℂ) ∈ Matrix.unitaryGroup (Fin w) ℂ)
                rw [Matrix.mem_unitaryGroup_iff] at hkron ⊢
                ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
                rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
                by_cases hb : b₁ = b₂
                · subst hb
                  rw [Finset.sum_eq_single b₁]
                  · cases b₁
                    · simp [controlled, Matrix.star_apply, Matrix.one_apply]
                    · have hmul := congrArg (fun M : Matrix _ _ ℂ => M x₁ x₂) hkron
                      simpa [controlled, Matrix.star_apply, Matrix.mul_apply, Matrix.one_apply] using hmul
                  · intro c _ hcb
                    exact Finset.sum_eq_zero fun z _ => by simp [controlled, Matrix.star_apply, hcb.symm]
                  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
                · simp only [Prod.mk.injEq, hb, false_and, if_false]
                  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
                  by_cases hcb : b₁ = c
                  · subst hcb; simp [controlled, Matrix.star_apply, Ne.symm hb]
                  · simp [controlled, hcb]
              exact submatrix_mem_unitary lay hctrl
          have hrev_unit : ∀ L : List (Matrix (Qubits (a + 1) × Fin n) (Qubits (a + 1) × Fin n) ℂ),
              (∀ A ∈ L, A ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ) →
              L.prod ∈ Matrix.unitaryGroup (Qubits (a + 1) × Fin n) ℂ := by
            intro L hL
            induction L with
            | nil => exact one_mem _
            | cons A L ih =>
                rw [List.prod_cons]
                exact mul_mem (hL A (by simp)) (ih fun B hB => hL B (by simp [hB]))
          rw [FiniteOracleCircuit.unitary]
          refine hrev_unit _ fun A hA => ?_
          rw [List.mem_reverse, List.mem_map] at hA
          rcases hA with ⟨s, hs, rfl⟩
          exact hstep s hs
        refine ⟨hc_unit, ?_⟩
        -- Build SVD of U = (O 0)ᴴ projected by Proj = ProjMat a n
        have hO0_unit : O 0 ∈ Matrix.unitaryGroup (Qubits a × Fin n) ℂ := hBE.1
        have hblk_O0 : blockOf (zeroAnc a) (O 0) = M := blockOf_eq_of_isBlockEncoding_zero hBE
        let U : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ := (O 0)ᴴ
        have hU_unit : U ∈ Matrix.unitaryGroup (Qubits a × Fin n) ℂ :=
          unitary_conjTranspose_mem hO0_unit
        let Proj := ProjMat a n
        have hP : IsStarProjection Proj := ProjMat_isStarProj a n
        obtain ⟨S, _, _⟩ := definition_11_svd_exists U Proj Proj hU_unit hP hP
        have ⟨hSd, hSdt⟩ := svd_trace_dim S
        have hSmin : min S.d S.dt = n := by rw [hSd, hSdt, min_self]
        let ed : Fin n ≃ Fin S.d := finCongr hSd.symm
        let edt : Fin n ≃ Fin S.dt := finCongr hSdt.symm
        let emin : Fin n ≃ Fin (min S.d S.dt) := finCongr hSmin.symm
        have hψmin : ∀ i : Fin n, S.ψmin (emin i) = S.ψ (ed i) := by
          intro i; simp only [ProjUnitarySVD.ψmin]; exact congrArg S.ψ (Fin.ext rfl)
        have hψtmin : ∀ i : Fin n, S.ψtmin (emin i) = S.ψt (edt i) := by
          intro i; simp only [ProjUnitarySVD.ψtmin]; exact congrArg S.ψt (Fin.ext rfl)
        let u : Fin n → Fin n → ℂ := fun i x => S.ψ (ed i) (zeroAnc a, x)
        let v : Fin n → Fin n → ℂ := fun i x => S.ψt (edt i) (zeroAnc a, x)
        let σ : Fin n → ℝ := fun i => S.ς (emin i)
        let U_mat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun x i => u i x
        let V_mat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun x i => v i x
        have hsupp := svd_vecs_support_zeroAnc S
        have hUmat_hm : U_matᴴ * U_mat = 1 := by
          ext i j
          rw [Matrix.mul_apply, Matrix.one_apply]
          have hsum : ∑ x : Fin n, U_matᴴ i x * U_mat x j =
              ∑ p : Qubits a × Fin n, star (S.ψ (ed i) p) * S.ψ (ed j) p := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroAnc a)]
            · refine Finset.sum_congr rfl fun x _ => ?_
              simp [U_mat, u, Matrix.conjTranspose_apply]
            · intro z _ hz
              exact Finset.sum_eq_zero fun x _ => by
                simp [hsupp.1 (ed i) (z, x) hz]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hsum]
          change star (S.ψ (ed i)) ⬝ᵥ S.ψ (ed j) = if i = j then 1 else 0
          rw [S.orthonormal_ψ (ed i) (ed j)]
          simp [ed.injective.eq_iff]
        have hUmat_mh : U_mat * U_matᴴ = 1 := by
          ext x y
          rw [Matrix.mul_apply, Matrix.one_apply]
          have hPxy : Proj (zeroAnc a, x) (zeroAnc a, y) = if x = y then 1 else 0 := by
            simp [Proj, ProjMat, Matrix.diagonal_apply]
          have hspan := congrArg (fun A : Matrix _ _ ℂ => A (zeroAnc a, x) (zeroAnc a, y)) S.span_ψ
          rw [hPxy] at hspan
          rw [hspan, Matrix.sum_apply]
          rw [← ed.sum_comp (fun k => Matrix.vecMulVec (S.ψ k) (star (S.ψ k)) (zeroAnc a, x) (zeroAnc a, y))]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [U_mat, u, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
        have hUmat_unit : U_mat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact hUmat_mh
        have hVmat_hm : V_matᴴ * V_mat = 1 := by
          ext i j
          rw [Matrix.mul_apply, Matrix.one_apply]
          have hsum : ∑ x : Fin n, V_matᴴ i x * V_mat x j =
              ∑ p : Qubits a × Fin n, star (S.ψt (edt i) p) * S.ψt (edt j) p := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroAnc a)]
            · refine Finset.sum_congr rfl fun x _ => ?_
              simp [V_mat, v, Matrix.conjTranspose_apply]
            · intro z _ hz
              exact Finset.sum_eq_zero fun x _ => by
                simp [hsupp.2 (edt i) (z, x) hz]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hsum]
          change star (S.ψt (edt i)) ⬝ᵥ S.ψt (edt j) = if i = j then 1 else 0
          rw [S.orthonormal_ψt (edt i) (edt j)]
          simp [edt.injective.eq_iff]
        have hVmat_mh : V_mat * V_matᴴ = 1 := by
          ext x y
          rw [Matrix.mul_apply, Matrix.one_apply]
          have hPxy : Proj (zeroAnc a, x) (zeroAnc a, y) = if x = y then 1 else 0 := by
            simp [Proj, ProjMat, Matrix.diagonal_apply]
          have hspan := congrArg (fun A : Matrix _ _ ℂ => A (zeroAnc a, x) (zeroAnc a, y)) S.span_ψt
          rw [hPxy] at hspan
          rw [hspan, Matrix.sum_apply]
          rw [← edt.sum_comp (fun k => Matrix.vecMulVec (S.ψt k) (star (S.ψt k)) (zeroAnc a, x) (zeroAnc a, y))]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [V_mat, v, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
        have hVmat_unit : V_mat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact hVmat_mh
        have hsvt_block : ∀ (f' : ℝ → ℂ),
            Matrix.of (fun x y : Fin n => svtOdd f' S (zeroAnc a, x) (zeroAnc a, y)) =
              V_mat * Matrix.diagonal (fun i => f' (σ i)) * U_matᴴ := by
          intro f'
          ext x y
          simp only [Matrix.of_apply, svtOdd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.vecMulVec_apply]
          rw [← emin.sum_comp]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_diagonal, hψmin i, hψtmin i]
          simp [V_mat, U_mat, u, v, σ, Matrix.conjTranspose_apply]
          ring
        have hM_adj : Mᴴ = V_mat * Matrix.diagonal (fun i => (σ i : ℂ)) * U_matᴴ := by
          have hsvd : Proj * U * Proj = svtOdd (fun x => (x : ℂ)) S := by
            ext p q
            simp only [svtOdd, S.svd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.vecMulVec_apply]
            rfl
          have hPU : Matrix.of (fun x y : Fin n => (Proj * U * Proj) (zeroAnc a, x) (zeroAnc a, y)) = Mᴴ := by
            ext x y
            simp only [Matrix.of_apply, Proj, ProjMat, Matrix.mul_diagonal, Matrix.diagonal_mul,
              if_true, U, Matrix.conjTranspose_apply]
            rw [← hblk_O0]
            simp [blockOf]
          rw [← hPU, hsvd]
          exact hsvt_block (fun x => (x : ℂ))
        have hM_eq : M = U_mat * Matrix.diagonal (fun i => (σ i : ℂ)) * V_matᴴ := by
          have h := congrArg Matrix.conjTranspose hM_adj
          rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose] at h
          have hdiag : Matrix.diagonal (star fun i : Fin n => (σ i : ℂ)) =
              Matrix.diagonal fun i : Fin n => (σ i : ℂ) := by
            congr 1; funext i; simp [Complex.conj_ofReal]
          rw [hdiag] at h
          simpa only [mul_assoc] using h
        have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
        have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
        have hσ_pos : ∀ i : Fin n, 0 < σ i := by
          intro i
          have hDmul : Matrix.diagonal (fun k : Fin n => (σ k : ℂ)) * (V_matᴴ * M⁻¹ * U_mat) = 1 := by
            calc Matrix.diagonal (fun k : Fin n => (σ k : ℂ)) * (V_matᴴ * M⁻¹ * U_mat)
                = (U_matᴴ * (U_mat * Matrix.diagonal (fun k : Fin n => (σ k : ℂ)) * V_matᴴ) * V_mat) *
                    (V_matᴴ * M⁻¹ * U_mat) := by
                  simp only [← mul_assoc]
                  rw [hUmat_hm, one_mul]
                  simp only [mul_assoc, hVmat_hm, mul_one]
              _ = U_matᴴ * (M * (V_mat * V_matᴴ) * M⁻¹) * U_mat := by
                  rw [← hM_eq]; simp only [mul_assoc]
              _ = U_matᴴ * (M * M⁻¹) * U_mat := by rw [hVmat_mh, mul_one]
              _ = U_matᴴ * U_mat := by rw [hMM, mul_one]
              _ = 1 := hUmat_hm
          have hii := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) hDmul
          rw [Matrix.mul_apply, Matrix.one_apply, if_pos rfl] at hii
          have hsum : ∑ k : Fin n, (Matrix.diagonal (fun k : Fin n => (σ k : ℂ))) i k *
              (V_matᴴ * M⁻¹ * U_mat) k i = (σ i : ℂ) * (V_matᴴ * M⁻¹ * U_mat) i i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [hki.symm]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hsum] at hii
          have hne0 : (σ i : ℂ) ≠ 0 := fun hz => by simp [hz] at hii
          have hne0_r : σ i ≠ 0 := fun hz => hne0 (by simp [hz])
          exact lt_of_le_of_ne (S.ς_nonneg (emin i)) (Ne.symm hne0_r)
        have hMinv_eq : M⁻¹ = V_mat * Matrix.diagonal (fun i => ((σ i : ℂ))⁻¹) * U_matᴴ := by
          refine Matrix.inv_eq_right_inv ?_
          calc M * (V_mat * Matrix.diagonal (fun i => ((σ i : ℂ))⁻¹) * U_matᴴ)
              = (U_mat * Matrix.diagonal (fun i => (σ i : ℂ)) * V_matᴴ) *
                  (V_mat * Matrix.diagonal (fun i => ((σ i : ℂ))⁻¹) * U_matᴴ) := by
                rw [hM_eq]
            _ = U_mat * (Matrix.diagonal (fun i => (σ i : ℂ)) * (V_matᴴ * V_mat) *
                  Matrix.diagonal (fun i => ((σ i : ℂ))⁻¹)) * U_matᴴ := by
                simp only [mul_assoc]
            _ = U_mat * (Matrix.diagonal (fun i => (σ i : ℂ)) *
                  Matrix.diagonal (fun i => ((σ i : ℂ))⁻¹)) * U_matᴴ := by
                rw [hVmat_hm, mul_one]
            _ = U_mat * 1 * U_matᴴ := by
                congr 2
                rw [Matrix.diagonal_mul_diagonal]
                ext i j
                by_cases hij : i = j
                · subst hij
                  simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ_pos i).ne')]
                · simp [hij]
            _ = 1 := by rw [mul_one, hUmat_mh]
        have hσ_bd : ∀ i : Fin n, 1 / B ≤ σ i ∧ σ i ≤ 1 := by
          intro i
          have hspec_U : specNorm U ≤ 1 := specNorm_unitary_le_one hU_unit
          have hspec_Madj : specNorm Mᴴ ≤ 1 := by
            have hMadj_eq : Mᴴ = blockOf (zeroAnc a) U := by
              ext x y; simp [blockOf, U, Matrix.conjTranspose_apply, ← hblk_O0]
            rw [hMadj_eq]
            exact (specNorm_blockOf_le (zeroAnc a) U).trans hspec_U
          have hVconj_unit : V_matᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
            unitary_conjTranspose_mem hVmat_unit
          have hUconj_unit : U_matᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
            unitary_conjTranspose_mem hUmat_unit
          have hle1 : σ i ≤ 1 := by
            have hDM : Matrix.diagonal (fun k : Fin n => (σ k : ℂ)) = V_matᴴ * Mᴴ * U_mat := by
              rw [hM_adj]
              simp only [← mul_assoc]
              rw [hVmat_hm, one_mul]
              simp only [mul_assoc, hUmat_hm, mul_one]
            have hnorm_ket : ‖(ket i : EuclideanSpace ℂ (Fin n))‖ = 1 := by
              simp [ket]
            have hactD : ‖act (Matrix.diagonal (fun k : Fin n => (σ k : ℂ))) (ket i)‖ = σ i := by
              have heq : act (Matrix.diagonal (fun k : Fin n => (σ k : ℂ))) (ket i) =
                  (σ i : ℂ) • ket i := by
                ext j
                simp [act, ket, PiLp.single_apply]
              rw [heq, norm_smul, hnorm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (hσ_pos i)]
            have hspecD : specNorm (Matrix.diagonal (fun k : Fin n => (σ k : ℂ))) ≤ 1 := by
              rw [hDM]
              calc specNorm (V_matᴴ * Mᴴ * U_mat)
                  ≤ specNorm (V_matᴴ * Mᴴ) * specNorm U_mat := specNorm_mul_le _ _
                _ ≤ (specNorm V_matᴴ * specNorm Mᴴ) * specNorm U_mat :=
                    mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (norm_nonneg _)
                _ ≤ (1 * 1) * 1 :=
                    mul_le_mul
                      (mul_le_mul (specNorm_unitary_le_one hVconj_unit) hspec_Madj
                        (norm_nonneg _) zero_le_one)
                      (specNorm_unitary_le_one hUmat_unit) (norm_nonneg _) (by positivity)
                _ = 1 := by norm_num
            calc σ i = ‖act (Matrix.diagonal (fun k : Fin n => (σ k : ℂ))) (ket i)‖ := hactD.symm
              _ ≤ specNorm (Matrix.diagonal (fun k : Fin n => (σ k : ℂ))) *
                    ‖(ket i : EuclideanSpace ℂ (Fin n))‖ := norm_act_le _ _
              _ ≤ 1 * 1 := by rw [hnorm_ket]; exact mul_le_mul_of_nonneg_right hspecD zero_le_one
              _ = 1 := one_mul 1
          have hgeB : 1 / B ≤ σ i := by
            have hDinv : Matrix.diagonal (fun k : Fin n => ((σ k : ℂ))⁻¹) =
                V_matᴴ * M⁻¹ * U_mat := by
              rw [hMinv_eq]
              simp only [← mul_assoc]
              rw [hVmat_hm, one_mul]
              simp only [mul_assoc, hUmat_hm, mul_one]
            have hnorm_ket : ‖(ket i : EuclideanSpace ℂ (Fin n))‖ = 1 := by
              simp [ket]
            have hactD : ‖act (Matrix.diagonal (fun k : Fin n => ((σ k : ℂ))⁻¹)) (ket i)‖ =
                (σ i)⁻¹ := by
              have heq : act (Matrix.diagonal (fun k : Fin n => ((σ k : ℂ))⁻¹)) (ket i) =
                  ((σ i : ℂ))⁻¹ • ket i := by
                ext j
                simp [act, ket, PiLp.single_apply]
              rw [heq, norm_smul, hnorm_ket, mul_one, norm_inv, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (hσ_pos i)]
            have hspecD : specNorm (Matrix.diagonal (fun k : Fin n => ((σ k : ℂ))⁻¹)) ≤ B := by
              rw [hDinv]
              calc specNorm (V_matᴴ * M⁻¹ * U_mat)
                  ≤ specNorm (V_matᴴ * M⁻¹) * specNorm U_mat := specNorm_mul_le _ _
                _ ≤ (specNorm V_matᴴ * specNorm M⁻¹) * specNorm U_mat :=
                    mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (norm_nonneg _)
                _ ≤ (1 * B) * 1 :=
                    mul_le_mul
                      (mul_le_mul (specNorm_unitary_le_one hVconj_unit) hMinv
                        (norm_nonneg _) zero_le_one)
                      (specNorm_unitary_le_one hUmat_unit) (norm_nonneg _) (by linarith)
                _ = B := by norm_num
            have hinv_le : (σ i)⁻¹ ≤ B := by
              calc (σ i)⁻¹ = ‖act (Matrix.diagonal (fun k : Fin n => ((σ k : ℂ))⁻¹)) (ket i)‖ :=
                    hactD.symm
                _ ≤ specNorm (Matrix.diagonal (fun k : Fin n => ((σ k : ℂ))⁻¹)) *
                      ‖(ket i : EuclideanSpace ℂ (Fin n))‖ := norm_act_le _ _
                _ ≤ B * 1 := by rw [hnorm_ket]; exact mul_le_mul_of_nonneg_right hspecD zero_le_one
                _ = B := mul_one B
            rw [one_div]
            exact inv_le_of_inv_le₀ (hσ_pos i) hinv_le
          exact ⟨hgeB, hle1⟩
        have hthm17_pos := (theorem_17 U Proj Proj hU_unit hP hP d Φ P hΦ S).1 hodd
        have hthm17_neg := (theorem_17 U Proj Proj hU_unit hP hP d (-Φ)
          (P.map (starRingEnd ℂ)) (qspRefl_neg_eval Φ P hΦ) S).1 hodd
        have hblk_circuit : blockOf (zeroAnc (a + 1)) ((qspCircuit a n d Φ).unitary O) =
            V_mat * Matrix.diagonal (fun i => ((PR.eval (σ i) : ℝ) : ℂ)) * U_matᴴ := by
          have h1 := qspCircuit_blockOf a n d Φ O
          dsimp only at h1
          change blockOf (zeroAnc (a + 1)) ((qspCircuit a n d Φ).unitary O) =
            Matrix.of (fun i j =>
              ((1 / 2 : ℂ) • (Proj * altPhaseSeq U Proj Proj Φ * Proj +
                Proj * altPhaseSeq U Proj Proj (-Φ) * Proj)) (zeroAnc a, i) (zeroAnc a, j)) at h1
          rw [← hthm17_pos, ← hthm17_neg, svtOdd_rePart_eq S P PR hre] at h1
          rw [h1]
          exact hsvt_block (fun x : ℝ => ((PR.eval x : ℝ) : ℂ))
        have hsmul_Minv : ((3 / (4 * B) : ℝ) : ℂ) • M⁻¹ =
            V_mat * Matrix.diagonal (fun i => ((3 / (4 * B * σ i) : ℝ) : ℂ)) * U_matᴴ := by
          rw [hMinv_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
            push_cast
            ring
          · simp [hij]
        have hdiff_eq : (1 : ℂ) • (Matrix.of fun i j : Fin n =>
              (qspCircuit a n d Φ).unitary O (zeroAnc (a + 1), i) (zeroAnc (a + 1), j)) -
            ((3 / (4 * B) : ℝ) : ℂ) • M⁻¹ =
            V_mat * Matrix.diagonal (fun i =>
              ((PR.eval (σ i) - 3 / (4 * B * σ i) : ℝ) : ℂ)) * U_matᴴ := by
          change (1 : ℂ) • blockOf (zeroAnc (a + 1)) ((qspCircuit a n d Φ).unitary O) -
            ((3 / (4 * B) : ℝ) : ℂ) • M⁻¹ = _
          rw [one_smul, hblk_circuit, hsmul_Minv, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_sub]
          · simp [hij]
        simp only [Complex.ofReal_one]
        rw [hdiff_eq]
        have hdiag_bd : specNorm (Matrix.diagonal (fun i : Fin n =>
            ((PR.eval (σ i) - 3 / (4 * B * σ i) : ℝ) : ℂ))) ≤ delta := by
          refine specNorm_diagonal_le _ hδ0.le fun i => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          have happ := invPoly_approx hB hδ0 hδ1 (σ i) (hσ_bd i)
          linarith
        have hUconj_unit : U_matᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
          unitary_conjTranspose_mem hUmat_unit
        calc specNorm (V_mat * Matrix.diagonal (fun i =>
              ((PR.eval (σ i) - 3 / (4 * B * σ i) : ℝ) : ℂ)) * U_matᴴ)
            ≤ specNorm (V_mat * Matrix.diagonal _) * specNorm U_matᴴ := specNorm_mul_le _ _
          _ ≤ (specNorm V_mat * specNorm (Matrix.diagonal _)) * specNorm U_matᴴ :=
              mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (norm_nonneg _)
          _ ≤ (1 * delta) * 1 :=
              mul_le_mul
                (mul_le_mul (specNorm_unitary_le_one hVmat_unit) hdiag_bd
                  (norm_nonneg _) zero_le_one)
                (specNorm_unitary_le_one hUconj_unit) (norm_nonneg _) (by positivity)
          _ = delta := by norm_num

end BlockInversionProof

open scoped Matrix ComplexConjugate ENNReal ComplexOrder
open QAlgorithms QAlgorithms.OptimalQLSPPaper

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (a n : ℕ) (B delta : ℝ), 1 ≤ B → 0 < delta → delta < 1 / 2 →
      ∃ (a' : ℕ) (c : FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits a' × Fin n)),
        (c.queryCount 0 : ℝ) ≤ C * B * Real.log (2 / delta) ∧
        ∀ (M : Matrix (Fin n) (Fin n) ℂ)
          (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ),
          IsUnit M → specNorm M⁻¹ ≤ B → IsBlockEncoding (zeroAnc a) (O 0) 1 0 M →
          IsBlockEncoding (zeroAnc a') (c.unitary O) 1 delta (((3 / (4 * B) : ℝ) : ℂ) • M⁻¹) :=
  BlockInversionProof.block_inversion_aux
