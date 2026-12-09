-- Prove2me | solution 1 for HKOT23.FiniteSampler.finite_walk_energy_contraction
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:33:29.388549+00:00
-- url     : https://prove2.me/submissions/346a78e8-4dc4-423c-bf94-5f8b6061923f

import Mathlib
import Theorems.hex_f5.hex_79.Thm_HKOT23_FiniteSampler_haar_chain_gap_energy_comparison
import Theorems.hex_a4.hex_55.Thm_HKOT23_FiniteSampler_projected_energy_implies_contraction

set_option autoImplicit false
set_option linter.all false

open ContinuousLinearMap InnerProductSpace

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (Q : Fin n → E →L[ℂ] E) (P : E →L[ℂ] E)
    (V : Fin N → E →ₗᵢ[ℂ] E)
    (T : E →L[ℂ] E)
    (hT : T = (N:ℂ)⁻¹ • ∑ j, (V j).toContinuousLinearMap)
    (hSym : T.IsSymmetric) (hP : P.IsSymmetric)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P)
    (hcomp : ‖1-P‖ ≤ 1)
    (hQ : ∀ i, (Q i).IsSymmetric) (hQQ : ∀ i, Q i*Q i=Q i)
    (gamma B delta : ℝ)
    (hB : 0 < B) (hd : 0 ≤ delta) (hd' : delta ≤ 1)
    (hBudget : 2*(N:ℝ)*B*delta ≤ (n:ℝ)*gamma)
    (hgap : ‖((n:ℂ)⁻¹ • (∑ i, Q i))-P‖ ≤ 1-gamma)
    (hLazy : ∀ x, 0 ≤ (inner ℂ (T x) x).re)
    (hLocal : ∀ x, P x=0 → (∑ i, ‖x-Q i x‖^2) ≤ B*(∑ j, ‖V j x-x‖^2)) :
    ‖T-P‖ ≤ 1-delta := by
  apply HKOT23.FiniteSampler.projected_energy_implies_contraction
    T P delta hd hd' hSym hP hTP hPT hPP hcomp
  intro x hx
  refine ⟨hLazy x,?_⟩
  have E (j : Fin N) : ‖V j x-x‖^2 = 2*(‖x‖^2-(inner ℂ (V j x) x).re) := by
    rw [norm_sub_sq (𝕜 := ℂ),LinearIsometry.norm_map,RCLike.re_eq_complex_re]
    ring
  have hSum :
      (∑ j, (inner ℂ (V j x) x).re) = (N:ℝ)*(inner ℂ (T x) x).re := by
    have H : (∑ j, V j x) = (N:ℂ) • T x := by
      conv_rhs => rw [hT]
      rw [smul_apply,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hN.ne'),one_smul]
      simp only [ContinuousLinearMap.sum_apply,LinearIsometry.coe_toContinuousLinearMap]
    rw [← Complex.re_sum,← sum_inner,H,inner_smul_left]
    simp
  have Energy : (∑ j, ‖V j x-x‖^2) =
      2*(N:ℝ)*(‖x‖^2-(inner ℂ (T x) x).re) := by
    simp_rw [E]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,hSum]
    simp
    ring
  have H := (HKOT23.FiniteSampler.haar_chain_gap_energy_comparison
    n hn Q P hQ hQQ gamma hgap x hx).trans (hLocal x hx)
  rw [Energy] at H
  have hD := mul_le_mul_of_nonneg_right hBudget (sq_nonneg ‖x‖)
  have hFactor : 0 < 2*(N:ℝ)*B := by positivity
  have hf : (2*(N:ℝ)*B)*(delta*‖x‖^2) ≤
      (2*(N:ℝ)*B)*(‖x‖^2-(inner ℂ (T x) x).re) := by
    linear_combination H + hD
  have hb := (mul_le_mul_iff_right₀ hFactor).mp hf
  nlinarith
