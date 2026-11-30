-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_split_drop_tau_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:06:28.922782+00:00
-- url     : https://prove2.me/submissions/36b31e7d-4063-469a-9b3a-0b90c5c770f9

import Mathlib

theorem solution (G G' : ℝ → ℝ) (γ q τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hp : HasDerivAt G (G' (q - τ * (γ * q * (1 - q) / (τ * (1 - τ)))))
      (q - τ * (γ * q * (1 - q) / (τ * (1 - τ)))))
    (hr : HasDerivAt G (G' (q + (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ)))))
      (q + (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))))) :
    HasDerivAt
      (fun s : ℝ => G q - (1 - s) * G (q - γ * q * (1 - q) / (1 - s)) -
        s * G (q + γ * q * (1 - q) / s))
      (G (q - τ * (γ * q * (1 - q) / (τ * (1 - τ)))) +
          τ * (γ * q * (1 - q) / (τ * (1 - τ))) *
            G' (q - τ * (γ * q * (1 - q) / (τ * (1 - τ)))) -
        (G (q + (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ)))) -
          (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))) *
            G' (q + (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))))))
      τ := by
  set c : ℝ := γ * q * (1 - q) with hc
  have h1τ : (1 - τ) ≠ 0 := by linarith
  have hτ : τ ≠ 0 := hτ0.ne'
  have ep : q - τ * (c / (τ * (1 - τ))) = q - c / (1 - τ) := by field_simp
  have er : q + (1 - τ) * (c / (τ * (1 - τ))) = q + c / τ := by field_simp
  have ea : τ * (c / (τ * (1 - τ))) = c / (1 - τ) := by field_simp
  have eb : (1 - τ) * (c / (τ * (1 - τ))) = c / τ := by field_simp
  rw [ep] at hp ⊢
  rw [er] at hr ⊢
  rw [ea, eb]
  -- derivative of s ↦ q - c/(1-s)
  have h0 : HasDerivAt (fun s : ℝ => 1 - s) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub 1
  have hu : HasDerivAt (fun s : ℝ => q - c / (1 - s)) (-(c / (1 - τ) ^ 2)) τ := by
    have h2 := ((hasDerivAt_const τ c).div h0 h1τ).const_sub q
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hv : HasDerivAt (fun s : ℝ => q + c / s) (-(c / τ ^ 2)) τ := by
    have h2 := ((hasDerivAt_const τ c).div (hasDerivAt_id τ) hτ).const_add q
    refine h2.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hGu := hp.comp τ hu
  have hGv := hr.comp τ hv
  have hA : HasDerivAt (fun s : ℝ => (1 - s) * G (q - c / (1 - s)))
      ((-1) * G (q - c / (1 - τ)) + (1 - τ) * (G' (q - c / (1 - τ)) * -(c / (1 - τ) ^ 2))) τ :=
    h0.mul hGu
  have hB : HasDerivAt (fun s : ℝ => s * G (q + c / s))
      (1 * G (q + c / τ) + τ * (G' (q + c / τ) * -(c / τ ^ 2))) τ :=
    (hasDerivAt_id τ).mul hGv
  have hall := ((hasDerivAt_const τ (G q)).sub hA).sub hB
  apply hall.congr_deriv
  field_simp
  ring
