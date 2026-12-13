-- Prove2me | solution 1 for ExpProductFormula.eq_149
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:22:33.198279+00:00
-- url     : https://prove2.me/submissions/50f6a607-f174-4369-94e5-e1c3ad92b81f

import Mathlib

set_option autoImplicit false

open NormedSpace Filter Topology Matrix

lemma w14_ExpProductFormula_eq_149_norm_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [NormOneClass 𝔸] [CompleteSpace 𝔸] (x : 𝔸) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h2 : HasSum (fun n : ℕ => ‖x‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖x‖
  rw [← h1.tsum_eq]
  refine tsum_of_norm_bounded h2 (fun n => ?_)
  rw [norm_smul, div_eq_inv_mul]
  simp only [norm_inv, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

lemma w14_ExpProductFormula_eq_149_exp_nsmul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (n : ℕ) (x : 𝔸) : exp (n • x) = exp x ^ n := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact NormedSpace.exp_nsmul n x

lemma w14_ExpProductFormula_eq_149_pow_sub {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] (P Q : 𝔸) (M : ℝ)
    (hM : 1 ≤ M) (hP : ‖P‖ ≤ M) (hQ : ‖Q‖ ≤ M) (n : ℕ) :
    ‖P ^ n - Q ^ n‖ ≤ n * M ^ n * ‖P - Q‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : P ^ (n + 1) - Q ^ (n + 1) = P * (P ^ n - Q ^ n) + (P - Q) * Q ^ n := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hM0 : 0 ≤ M := by linarith
    have h1 : ‖P * (P ^ n - Q ^ n)‖ ≤ M * (n * M ^ n * ‖P - Q‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hP ih (norm_nonneg _) hM0)
    have hQn : ‖Q ^ n‖ ≤ M ^ (n + 1) := by
      exact (norm_pow_le Q n).trans
        ((pow_le_pow_left₀ (norm_nonneg _) hQ n).trans
          (pow_le_pow_right₀ hM (Nat.le_succ n)))
    have h2 : ‖(P - Q) * Q ^ n‖ ≤ ‖P - Q‖ * M ^ (n + 1) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hQn (norm_nonneg _))
    rw [e]
    refine (norm_add_le _ _).trans ?_
    push_cast
    have : M * (n * M ^ n * ‖P - Q‖) + ‖P - Q‖ * M ^ (n + 1)
        = (n + 1) * M ^ (n + 1) * ‖P - Q‖ := by ring
    linarith

lemma w14_ExpProductFormula_eq_149_trotter {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [NormOneClass 𝔸] [CompleteSpace 𝔸] (X Y : 𝔸) :
    Tendsto (fun n : ℕ => (exp ((1 / (n : ℝ)) • X) * exp ((1 / (n : ℝ)) • Y)) ^ n) atTop
      (𝓝 (exp (X + Y))) := by
  set f : ℝ → 𝔸 := fun t => exp (t • X) * exp (t • Y) - exp (t • (X + Y)) with hf
  have hd : HasDerivAt f 0 0 := by
    have hX := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have hY := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
    have hXY := hasDerivAt_exp_smul_const (𝕂 := ℝ) (X + Y) 0
    have h := (hX.mul hY).sub hXY
    have e : (exp ((0 : ℝ) • X) * X * exp ((0 : ℝ) • Y) + exp ((0 : ℝ) • X) * (exp ((0 : ℝ) • Y) * Y)
        - exp ((0 : ℝ) • (X + Y)) * (X + Y)) = 0 := by
      simp [NormedSpace.exp_zero]
    rw [e] at h
    exact h
  have hf0 : f 0 = 0 := by simp [hf, NormedSpace.exp_zero]
  have hlo : f =o[𝓝 0] (fun t : ℝ => t) := by
    have := hasDerivAt_iff_isLittleO.1 hd
    simpa [hf0] using this
  have hu : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo2 := (hlo.comp_tendsto hu).norm_left
  have hlim : Tendsto (fun n : ℕ => ‖f (1 / (n : ℝ))‖ / (1 / (n : ℝ))) atTop (𝓝 0) :=
    hlo2.tendsto_div_nhds_zero
  set c := ‖X‖ + ‖Y‖ with hc
  have hlim2 : Tendsto (fun n : ℕ => Real.exp c * (‖f (1 / (n : ℝ))‖ / (1 / (n : ℝ)))) atTop (𝓝 0) := by
    simpa using hlim.const_mul (Real.exp c)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := 1 / (n : ℝ) with hu'
  have hupos : 0 < u := by positivity
  have hQ : exp (u • (X + Y)) ^ n = exp (X + Y) := by
    rw [← w14_ExpProductFormula_eq_149_exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hu']
    field_simp
    simp
  have hXY : ‖X + Y‖ ≤ c := norm_add_le _ _
  have bX : ‖exp (u • X)‖ ≤ Real.exp (u * ‖X‖) := by
    refine (w14_ExpProductFormula_eq_149_norm_exp _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hupos.le]
  have bY : ‖exp (u • Y)‖ ≤ Real.exp (u * ‖Y‖) := by
    refine (w14_ExpProductFormula_eq_149_norm_exp _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hupos.le]
  have bP : ‖exp (u • X) * exp (u • Y)‖ ≤ Real.exp (u * c) := by
    refine (norm_mul_le _ _).trans ?_
    rw [hc, mul_add, Real.exp_add]
    exact mul_le_mul bX bY (norm_nonneg _) (Real.exp_pos _).le
  have bQ : ‖exp (u • (X + Y))‖ ≤ Real.exp (u * c) := by
    refine (w14_ExpProductFormula_eq_149_norm_exp _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hupos.le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hXY hupos.le)
  have hc0 : 0 ≤ c := by positivity
  have hM1 : 1 ≤ Real.exp (u * c) := Real.one_le_exp (by positivity)
  have := w14_ExpProductFormula_eq_149_pow_sub _ _ _ hM1 bP bQ n
  rw [hQ] at this
  have hMn : Real.exp (u * c) ^ n = Real.exp c := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hu']; field_simp
  rw [hMn] at this
  refine this.trans (le_of_eq ?_)
  simp only [hf]
  rw [hu']; field_simp

open scoped Matrix.Norms.Operator in
lemma w14_ExpProductFormula_eq_149_main {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (β : ℝ) :
    Tendsto (fun n : ℕ => trace ((exp ((-(β / n)) • A) * exp ((-(β / n)) • B)) ^ n)) atTop
      (𝓝 (trace (exp ((-β) • (A + B))))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : ∀ M : Matrix ι ι ℂ, trace M = 0 := fun M => by simp [Matrix.trace]
    simp only [this]
    exact tendsto_const_nhds
  · have h := w14_ExpProductFormula_eq_149_trotter ((-β) • A) ((-β) • B)
    have h2 := (continuous_id.matrix_trace (R := ℂ) (n := ι)).tendsto _ |>.comp h
    rw [← smul_add] at h2
    refine h2.congr (fun n => ?_)
    simp only [Function.comp, smul_smul]
    congr 4 <;> ring_nf <;> rfl

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (β : ℝ) :
    Tendsto (fun n : ℕ => trace ((exp ((-(β / n)) • A) * exp ((-(β / n)) • B)) ^ n)) atTop
      (𝓝 (trace (exp ((-β) • (A + B))))) :=
  w14_ExpProductFormula_eq_149_main A B β
