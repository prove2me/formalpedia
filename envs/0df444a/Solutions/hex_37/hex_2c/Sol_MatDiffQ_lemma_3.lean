-- Prove2me | solution 1 for MatDiffQ.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:20:52.415501+00:00
-- url     : https://prove2.me/submissions/0ef524d8-24ce-4be7-868d-6feee39b55ef

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix

open MatDiffQ
open scoped Matrix.Norms.L2Operator
open Nat

namespace MD3

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

lemma norm_exp_le (X : Matrix ι ι ℂ) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hs := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
  calc ‖∑' n : ℕ, ((n ! : ℂ)⁻¹) • X ^ n‖ ≤ ∑' n : ℕ, ‖((n ! : ℂ)⁻¹) • X ^ n‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, ‖X‖ ^ n / n ! := by
        refine Summable.tsum_le_tsum (fun n => ?_) hs (Real.summable_pow_div_factorial ‖X‖)
        rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simpa using norm_one_le
        · exact norm_pow_le' X hn
    _ = Real.exp ‖X‖ := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma vnorm_eq (y : ι → ℂ) : vnorm y = ‖(EuclideanSpace.equiv ι ℂ).symm y‖ := by
  rw [EuclideanSpace.norm_eq, vnorm]
  rfl

lemma vnorm_mulVec_le (P : Matrix ι ι ℂ) (y : ι → ℂ) : vnorm (P *ᵥ y) ≤ ‖P‖ * vnorm y := by
  rw [vnorm_eq, vnorm_eq]
  exact Matrix.l2_opNorm_mulVec P ((EuclideanSpace.equiv ι ℂ).symm y)

lemma specNorm_eq (A : Matrix ι ι ℂ) : specNorm A = ‖A‖ := rfl

lemma norm_expT_le (u : ℝ) (A : Matrix ι ι ℂ) : ‖expT u A‖ ≤ Real.exp (|u| * ‖A‖) := by
  unfold expT mexp
  refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

lemma expT_add (u v : ℝ) (A : Matrix ι ι ℂ) : expT (u + v) A = expT u A * expT v A := by
  unfold expT mexp
  rw [← Matrix.exp_add_of_commute]
  · congr 1
    push_cast
    rw [add_smul]
  · exact (Commute.refl A).smul_left _ |>.smul_right _

end MD3

/-- **Lemma 3** (Norm of the history state; arXiv:2605.16195v1, p. 10). Let `t ≥ 0`, `a > 0`
with `‖A‖ ≤ a`, and `M = ⌈ta⌉`. Then
`N_A = ∑_{m<M} ‖e^{tmA/M} x‖² + R‖e^{tA} x‖² ≤ e² (M/t) ∫₀ᵗ ds ‖e^{sA} x‖² + R‖e^{tA} x‖²`.
(At `t = 0` both sides equal `R‖x‖²`, with `M/t = 0/0 = 0`.) -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (a t : ℝ)
    (ha : 0 < a) (hA : specNorm A ≤ a) (ht : 0 ≤ t) (R : ℕ) (x : ι → ℂ) :
    normHist A t ⌈t * a⌉₊ R x ≤
      Real.exp 2 * ((⌈t * a⌉₊ : ℝ) / t) * (∫ s in (0 : ℝ)..t, vnorm (expT s A *ᵥ x) ^ 2) +
        R * vnorm (expT t A *ᵥ x) ^ 2 := by
  classical
  unfold normHist
  set M := ⌈t * a⌉₊ with hM
  suffices hmain : ∑ m ∈ Finset.range M, vnorm (expT (t * m / M) A *ᵥ x) ^ 2 ≤
      Real.exp 2 * ((M : ℝ) / t) * (∫ s in (0 : ℝ)..t, vnorm (expT s A *ᵥ x) ^ 2) by linarith
  rcases eq_or_lt_of_le ht with ht0 | htpos
  · subst ht0
    simp [hM]
  have hMpos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  set hs := t / M with hhs
  have hspos : 0 < hs := div_pos htpos hMR
  have hsa : hs * a ≤ 1 := by
    rw [hhs, div_mul_eq_mul_div, div_le_one hMR]
    exact Nat.le_ceil _
  set g : ℝ → ℝ := fun s => vnorm (expT s A *ᵥ x) ^ 2 with hg
  have hvc : Continuous fun y : ι → ℂ => vnorm y := by
    unfold vnorm
    exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ =>
      (continuous_norm.comp (continuous_apply i)).pow 2)
  have hgc : Continuous g := by
    have h1 : Continuous fun s : ℝ => expT s A := by
      unfold expT mexp
      have hcont : Continuous (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
        continuous_iff_continuousAt.mpr fun X => (NormedSpace.exp_analytic (𝕂 := ℂ) X).continuousAt
      exact hcont.comp (Complex.continuous_ofReal.smul continuous_const)
    have h2 : Continuous fun s : ℝ => expT s A *ᵥ x := h1.matrix_mulVec continuous_const
    exact (hvc.comp h2).pow 2
  -- the pointwise comparison on one piece
  have hpt : ∀ m : ℕ, ∀ s ∈ Set.Icc (hs * m) (hs * (m + 1)),
      vnorm (expT (hs * m) A *ᵥ x) ^ 2 ≤ Real.exp 2 * g s := by
    intro m s hsI
    have hsplit : expT (hs * m) A = expT (hs * m - s) A * expT s A := by
      rw [← MD3.expT_add]
      congr 1
      ring
    have h1 : vnorm (expT (hs * m) A *ᵥ x) ≤ Real.exp 1 * vnorm (expT s A *ᵥ x) := by
      rw [hsplit, ← Matrix.mulVec_mulVec]
      refine (MD3.vnorm_mulVec_le _ _).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      refine (MD3.norm_expT_le _ _).trans (Real.exp_le_exp.mpr ?_)
      have habs : |hs * m - s| ≤ hs := by
        rw [abs_le]
        constructor <;> nlinarith [hsI.1, hsI.2]
      have hA' : ‖A‖ ≤ a := hA
      calc |hs * m - s| * ‖A‖ ≤ hs * a := mul_le_mul habs hA' (norm_nonneg _) hspos.le
        _ ≤ 1 := hsa
    have h2 : 0 ≤ vnorm (expT (hs * m) A *ᵥ x) := Real.sqrt_nonneg _
    calc vnorm (expT (hs * m) A *ᵥ x) ^ 2 ≤ (Real.exp 1 * vnorm (expT s A *ᵥ x)) ^ 2 :=
          pow_le_pow_left₀ h2 h1 2
      _ = Real.exp 2 * g s := by
          rw [mul_pow, ← Real.exp_nat_mul]
          norm_num
          rfl
  -- integrate over each piece
  have hpiece : ∀ m : ℕ, hs * vnorm (expT (hs * m) A *ᵥ x) ^ 2 ≤
      Real.exp 2 * ∫ s in (hs * m)..(hs * (m + 1)), g s := by
    intro m
    have hle : hs * m ≤ hs * (m + 1) := by nlinarith
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle intervalIntegrable_const
      ((hgc.const_mul (Real.exp 2)).intervalIntegrable _ _) (fun s hsI => hpt m s hsI)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at h
    calc hs * vnorm (expT (hs * m) A *ᵥ x) ^ 2
        = (hs * (m + 1) - hs * m) * vnorm (expT (hs * m) A *ᵥ x) ^ 2 := by ring
      _ ≤ Real.exp 2 * ∫ s in (hs * m)..(hs * (m + 1)), g s := h
  have hsum : ∑ m ∈ Finset.range M, ∫ s in (hs * m)..(hs * (m + 1)), g s
      = ∫ s in (0 : ℝ)..t, g s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => hs * k)
      (n := M) (f := g) (μ := MeasureTheory.volume) (fun k _ => hgc.intervalIntegrable _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero] at h
    rw [h]
    congr 1
    rw [hhs]
    field_simp
  have htm : ∀ m : ℕ, t * m / M = hs * m := fun m => by rw [hhs]; ring
  simp_rw [htm]
  have h1 : hs * ∑ m ∈ Finset.range M, vnorm (expT (hs * m) A *ᵥ x) ^ 2 ≤
      Real.exp 2 * ∫ s in (0 : ℝ)..t, g s := by
    rw [Finset.mul_sum, ← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => hpiece m
  have hMt : (M : ℝ) / t = 1 / hs := by
    rw [hhs]
    field_simp
  rw [hMt]
  calc ∑ m ∈ Finset.range M, vnorm (expT (hs * m) A *ᵥ x) ^ 2
      = (1 / hs) * (hs * ∑ m ∈ Finset.range M, vnorm (expT (hs * m) A *ᵥ x) ^ 2) := by
        field_simp
    _ ≤ (1 / hs) * (Real.exp 2 * ∫ s in (0 : ℝ)..t, g s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp 2 * (1 / hs) * ∫ s in (0 : ℝ)..t, vnorm (expT s A *ᵥ x) ^ 2 := by ring
