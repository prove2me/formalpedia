-- Prove2me | solution 1 for MonotoneMVJump.Compare.zeta_quadratic_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:37:36.136158+00:00
-- url     : https://prove2.me/submissions/a86bce72-369b-4ee0-9dca-e2fa19fac475

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.T8Aux

/-- `(−1/f)'/(−1/f) = −f'/f` at a point where `f ≠ 0`, with Mathlib's `deriv` convention. -/
lemma deriv_neg_inv_div (f : ℝ → ℝ) (w : ℝ) (hf : f w ≠ 0) :
    deriv (fun v => -1 / f v) w / (-1 / f w) = -(deriv f w / f w) := by
  by_cases hd : DifferentiableAt ℝ f w
  · have h1 : (fun v => -1 / f v) = fun v => -(f v)⁻¹ := by
      funext v; rw [neg_div, one_div]
    rw [h1, deriv.fun_neg, deriv_fun_inv'' hd hf]
    field_simp
  · have h0 : deriv f w = 0 := deriv_zero_of_not_differentiableAt hd
    have hd' : ¬ DifferentiableAt ℝ (fun v => -1 / f v) w := by
      intro h
      apply hd
      have hne : (-1 / f w) ≠ 0 := by
        rw [neg_div]; exact neg_ne_zero.mpr (one_div_ne_zero hf)
      have := (differentiableAt_const (-1 : ℝ)).fun_div h hne
      have heq : (fun v => -1 / (-1 / f v)) = f := by
        funext v
        by_cases hv : f v = 0
        · simp [hv]
        · field_simp
      rwa [heq] at this
    rw [deriv_zero_of_not_differentiableAt hd', h0]
    simp

end MonotoneMVJump.Compare.T8Aux

open MonotoneMVJump.Compare

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G) :
    ∀ z s : ℝ,
      2 * zeta M G z s * (M.μ z - M.r) + zeta M G z s ^ 2 * M.σ z ^ 2
          + zeta M G z s ^ 2 * M.m z
        = M.σ z ^ 2 * M.b z ^ 2 * M.ρW ^ 2 / M.Sig z * (dz (Hf G) z s / Hf G z s) ^ 2
          - M.lam z := by
  intro z s
  obtain ⟨F, hF⟩ := hG
  have hGne : G z s ≠ 0 := by
    rw [hF.hopf_cole]; exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  have hS := (hM.Sig_pos z).ne'
  have hq : dz (Hf G) z s / Hf G z s = -(dz G z s / G z s) := by
    unfold dz Hf
    exact T8Aux.deriv_neg_inv_div (fun w => G w s) z hGne
  rw [hq]
  have hz : zeta M G z s = -(M.μ z - M.r - M.σ z * M.b z * M.ρW * (dz G z s / G z s)) / M.Sig z := by
    unfold zeta; rw [mul_div_assoc]
  rw [hz]
  generalize dz G z s / G z s = k
  simp only [Market.lam]
  have hS' : M.Sig z = M.σ z ^ 2 + M.m z := rfl
  field_simp
  rw [hS']
  ring
