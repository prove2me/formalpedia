-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_bounded_continuous_moment_test
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:24:56.972983+00:00
-- url     : https://prove2.me/submissions/f1baa380-0a3a-4004-9b59-77a14ea24859

import Mathlib
import Theorems.hex_9a.hex_09.Thm_AvramDividend_Classical_avram_p2_i_moment_envelope_test_tendsto
import Theorems.hex_0e.hex_80.Thm_AvramDividend_Classical_avram_p2_i_moment_weierstrass_with_tail
import Theorems.hex_c9.hex_a5.Thm_AvramDividend_Classical_avram_p2_i_moment_polynomial_tail_epsilon
open AvramDividend.Classical MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution
    {ι : Type*} (l : Filter ι) (μi : ι → Measure ℝ) (μ : Measure ℝ)
    (hpositive : ∀ i, ∀ᵐ z ∂μi i, 0 ≤ z)
    (hsupp : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) 1)
    (hpowi : ∀ i k, Integrable (fun z : ℝ => z^k) (μi i))
    (hpow : ∀ k, Integrable (fun z : ℝ => z^k) μ)
    (hmom : ∀ k, Tendsto (fun i => ∫ z : ℝ, z^k ∂μi i) l
      (𝓝 (∫ z : ℝ, z^k ∂μ)))
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0 : ℝ) 2))
    (M : ℝ) (hM : ∀ z, 0 ≤ z → |g z| ≤ M)
    (hgi : ∀ i, Integrable g (μi i)) (hgμ : Integrable g μ) :
    Tendsto (fun i => ∫ z, g z ∂μi i) l (𝓝 (∫ z, g z ∂μ)) := by 
  apply avram_p2_i_moment_envelope_test_tendsto l μi μ hpositive hsupp hpowi hpow hmom g hgi hgμ
  intro γ hγ
  have hhalf : 0 < γ/2 := by positivity
  obtain ⟨p,hp,K,_,htail⟩ := avram_p2_i_moment_weierstrass_with_tail g hg (γ/2) hhalf
  obtain ⟨J,_,hJ⟩ := avram_p2_i_moment_polynomial_tail_epsilon (Polynomial.C M) (γ/2) hhalf
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0 le_rfl)
  refine ⟨p,max K J,?_⟩
  intro z hz
  by_cases hz2 : z ≤ 2
  · have hpz := (hp z ⟨hz,hz2⟩).le
    rw [abs_sub_comm] at hpz
    have hnn : 0 ≤ z^(max K J) := pow_nonneg hz _
    nlinarith
  · have hz2' : 2 ≤ z := le_of_lt (lt_of_not_ge hz2)
    have hz1 : 1 ≤ z := by linarith
    have htail' := (htail z hz2').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (le_max_left K J)) hhalf.le)
    have hJM := hJ z hz2'
    simp only [Polynomial.eval_C,abs_of_nonneg hM0] at hJM
    have hJ' := hJM.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (le_max_right K J)) hhalf.le)
    calc
      _ ≤ |g z| + |p.eval z| := abs_sub _ _
      _ ≤ γ * z^(max K J) := by linarith [hM z hz]
      _ ≤ _ := by nlinarith
