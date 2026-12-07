-- Prove2me | solution 1 for SqrtQueries.proposition_3_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T21:58:52.173047+00:00
-- url     : https://prove2.me/submissions/30eb7832-edc5-4e30-8f60-cc2aa67f5f3f

import Mathlib
import Definitions.hex_55.hex_e5.Def_SqrtQueries_oracle

open scoped Matrix.Norms.L2Operator

open Matrix

lemma prop35_omega_pow_succ (N : ℕ) [NeZero N] (j : Fin N) :
    MagnonCode.AQEDC.omega N ^ ((j + 1 : Fin N) : ℕ) =
      MagnonCode.AQEDC.omega N * MagnonCode.AQEDC.omega N ^ (j : ℕ) := by
  have hp : IsPrimitiveRoot (MagnonCode.AQEDC.omega N) N := by
    unfold MagnonCode.AQEDC.omega
    exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have key : ∀ n : ℕ, MagnonCode.AQEDC.omega N ^ (n % N) = MagnonCode.AQEDC.omega N ^ n := by
    intro n
    conv_rhs => rw [← Nat.mod_add_div n N, pow_add, pow_mul, hp.pow_eq_one, one_pow, mul_one]
  rw [← pow_succ', Fin.val_add, Fin.val_one', Nat.add_mod_mod, key]

lemma prop35_norm_omega (N : ℕ) [NeZero N] (j : ℕ) :
    ‖MagnonCode.AQEDC.omega N ^ j‖ = 1 := by
  unfold MagnonCode.AQEDC.omega
  rw [norm_pow, Complex.norm_exp]
  have : (2 * Real.pi * Complex.I / N).re = 0 := by
    rw [show (2 * Real.pi * Complex.I / N : ℂ) = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simp
  simp [this]

lemma prop35_shift_unitary (N : ℕ) [NeZero N] :
    SqrtQueries.shiftOp N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, SqrtQueries.shiftOp, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (i + 1)] <;> intros <;> simp_all
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro k _
      by_cases hk : k = i + 1
      · have : k ≠ j + 1 := fun h => hij (by simpa [hk] using h)
        simp [hk, hij]
      · simp [hk]

lemma prop35_clock_unitary (N : ℕ) [NeZero N] :
    SqrtQueries.clockOp N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  unfold SqrtQueries.clockOp
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext j
  simp only [Pi.star_apply]
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    prop35_norm_omega]
  simp

lemma prop35_comm (N : ℕ) [NeZero N] :
    SqrtQueries.shiftOp N * SqrtQueries.clockOp N - SqrtQueries.clockOp N * SqrtQueries.shiftOp N =
      (1 - MagnonCode.AQEDC.omega N) • (SqrtQueries.shiftOp N * SqrtQueries.clockOp N) := by
  ext i j
  simp only [SqrtQueries.clockOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, SqrtQueries.shiftOp, Matrix.of_apply, smul_eq_mul]
  by_cases h : i = j + 1
  · subst h
    rw [prop35_omega_pow_succ]
    simp; ring
  · simp [h]

lemma prop35_norm_one_sub_omega (N : ℕ) [NeZero N] :
    ‖1 - MagnonCode.AQEDC.omega N‖ ≤ 2 * Real.pi / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi / N)
  rw [norm_sub_rev]
  unfold MagnonCode.AQEDC.omega
  rw [show (2 * Real.pi * Complex.I / N : ℂ) = Complex.I * ((2 * Real.pi / N : ℝ) : ℂ) by
    push_cast; ring]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma prop35_commutator_bound (N : ℕ) [NeZero N] :
    ‖SqrtQueries.smearA N * SqrtQueries.clockOp N - SqrtQueries.clockOp N * SqrtQueries.smearA N‖
      ≤ 2 * Real.pi / N := by
  set S := SqrtQueries.shiftOp N
  set D := SqrtQueries.clockOp N
  have hS : S ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := prop35_shift_unitary N
  have hD : D ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := prop35_clock_unitary N
  have hSs : star S ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := Unitary.star_mem hS
  have hSS : star S * S = 1 := Unitary.star_mul_self_of_mem hS
  have hSS' : S * star S = 1 := Unitary.mul_star_self_of_mem hS
  have hC : ‖S * D - D * S‖ ≤ 2 * Real.pi / N := by
    rw [prop35_comm, norm_smul, CStarRing.norm_mem_unitary_mul _ hS,
      CStarRing.norm_of_mem_unitary hD, mul_one]
    exact prop35_norm_one_sub_omega N
  have hC' : ‖star S * D - D * star S‖ ≤ 2 * Real.pi / N := by
    have : star S * D - D * star S = -(star S * (S * D - D * S) * star S) := by
      have e1 : star S * (S * D) * star S = D * star S := by
        rw [← mul_assoc, hSS, one_mul]
      have e2 : star S * (D * S) * star S = star S * D := by
        rw [mul_assoc, mul_assoc, hSS', mul_one]
      rw [mul_sub, sub_mul, e1, e2, neg_sub]
    rw [this, norm_neg, CStarRing.norm_mul_mem_unitary _ hSs, CStarRing.norm_mem_unitary_mul _ hSs]
    exact hC
  have hA : SqrtQueries.smearA N * D - D * SqrtQueries.smearA N =
      (1 / 2 : ℂ) • ((S * D - D * S) + (star S * D - D * star S)) := by
    simp only [SqrtQueries.smearA, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, S,
      Matrix.star_eq_conjTranspose]
    congr 1
    noncomm_ring
  rw [hA, norm_smul]
  calc ‖(1 / 2 : ℂ)‖ * ‖(S * D - D * S) + (star S * D - D * star S)‖
      ≤ (1 / 2) * (2 * Real.pi / N + 2 * Real.pi / N) := by
        have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
        rw [this]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hC hC')
    _ = 2 * Real.pi / N := by ring

lemma prop35_exp_add (N : ℕ) {x y : Matrix (Fin N) (Fin N) ℂ} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix (Fin N) (Fin N) ℂ)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix (Fin N) (Fin N) ℂ)).symm ▸ edist_lt_top _ _)

lemma prop35_exp_unitary (N : ℕ) {x : Matrix (Fin N) (Fin N) ℂ}
    (h : x ∈ skewAdjoint (Matrix (Fin N) (Fin N) ℂ)) :
    NormedSpace.exp x ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := by
  rw [Unitary.mem_iff, NormedSpace.star_exp, skewAdjoint.mem_iff.mp h,
    ← prop35_exp_add N (Commute.refl x).neg_left, ← prop35_exp_add N (Commute.refl x).neg_right,
    neg_add_cancel, add_neg_cancel, NormedSpace.exp_zero, and_self_iff]

theorem solution (N : ℕ) [NeZero N] :
    ‖SqrtQueries.oracle N false - SqrtQueries.oracle N true‖ ≤ Real.pi / (2 * N) := by
  set A := SqrtQueries.smearA N
  set D := SqrtQueries.clockOp N
  set X : Matrix (Fin N) (Fin N) ℂ := Complex.I • A with hX
  have hAsa : star A = A := by
    simp only [A, SqrtQueries.smearA, star_smul, star_add, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    rw [add_comm]; congr 1; simp
  have hskew : ∀ s : ℝ, s • X ∈ skewAdjoint (Matrix (Fin N) (Fin N) ℂ) := by
    intro s
    rw [skewAdjoint.mem_iff, star_smul, hX, star_smul, hAsa]
    simp [smul_neg]
  have hskew' : ∀ s : ℝ, s • (-X) ∈ skewAdjoint (Matrix (Fin N) (Fin N) ℂ) := by
    intro s
    rw [smul_neg]; exact (skewAdjoint _).neg_mem (hskew s)
  set f : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun s => NormedSpace.exp (s • X) * D * NormedSpace.exp (s • (-X)) with hf
  set C : Matrix (Fin N) (Fin N) ℂ := X * D - D * X
  have hd : ∀ s : ℝ, HasDerivAt f
      (NormedSpace.exp (s • X) * C * NormedSpace.exp (s • (-X))) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) s
    refine ((h1.mul_const D).mul h2).congr_deriv ?_
    simp only [C]
    noncomm_ring
  have hbound : ∀ s : ℝ, ‖NormedSpace.exp (s • X) * C * NormedSpace.exp (s • (-X))‖ ≤
      2 * Real.pi / N := by
    intro s
    rw [CStarRing.norm_mul_mem_unitary _ (prop35_exp_unitary N (hskew' s)),
      CStarRing.norm_mem_unitary_mul _ (prop35_exp_unitary N (hskew s))]
    have : C = Complex.I • (A * D - D * A) := by
      simp only [C, hX, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [this, norm_smul, Complex.norm_I, one_mul]
    exact prop35_commutator_bound N
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (a := 0) (b := 1 / 4)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hbound x) (1 / 4) (by norm_num)
  have hf0 : f 0 = SqrtQueries.oracle N false := by
    simp [hf, SqrtQueries.oracle, D]
  have hf1 : f (1 / 4) = SqrtQueries.oracle N true := by
    simp only [hf, SqrtQueries.oracle, D, hX]
    congr 2
    · rw [← smul_assoc]; congr 1; rw [Complex.real_smul]; push_cast; ring_nf; rfl
    · rw [smul_neg, ← smul_assoc, ← neg_smul]; congr 1; rw [Complex.real_smul]; push_cast; ring
  rw [← hf0, ← hf1, norm_sub_rev]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  calc ‖f (1 / 4) - f 0‖ ≤ 2 * Real.pi / N * (1 / 4 - 0) := hmv
    _ = Real.pi / (2 * N) := by field_simp; ring
