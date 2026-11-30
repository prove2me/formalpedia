-- Prove2me | solution 1 for MarkovScattering.Spacetime.axialPositiveEigenpair_iff_minkowski_of_above_streaming
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:40:57.29351+00:00
-- url     : https://prove2.me/submissions/6618afe2-e647-4599-8161-48a1c007a5ee

import Theorems.hex_67.hex_b2.Thm_MarkovScattering_Spacetime_axialDoppler_pos
import Theorems.hex_c7.hex_a2.Thm_MarkovScattering_Spacetime_axialRedraw_reciprocal_square
import Theorems.hex_ce.hex_46.Thm_MarkovScattering_Spacetime_axialEigenfunction_isPositive
import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem solution {γ q E : ℝ} (hγ : 0 < γ)
    (hE : |q| < E) :
    (∃ f : AxialObservable, IsPositiveAxialEigenpair γ q E f) ↔
      E ^ 2 - q ^ 2 = γ ^ 2 := by
  constructor
  · rintro ⟨f, hf⟩
    have hd : ∀ c ∈ Icc (-1 : ℝ) 1, (E - q * c) ^ 2 * f.1 c = γ ^ 2 * axialRedraw f.1 := by
      intro c hc
      obtain ⟨_, _, h1, h2⟩ := hf c hc
      change γ * (f.2 c - f.1 c) + q * c * f.1 c = (E - γ) * f.1 c at h1
      change γ * (axialRedraw f.1 - f.2 c) + q * c * f.2 c = (E - γ) * f.2 c at h2
      have h1' : (E - q * c) * f.1 c = γ * f.2 c := by linarith only [h1]
      have h2' : (E - q * c) * f.2 c = γ * axialRedraw f.1 := by linarith only [h2]
      calc
        _ = (E - q * c) * ((E - q * c) * f.1 c) := by ring
        _ = γ * ((E - q * c) * f.2 c) := by rw [h1']; ring
        _ = _ := by rw [h2']; ring
    have hc0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have hmass : 0 < γ ^ 2 * axialRedraw f.1 := by
      rw [← hd 0 hc0]
      exact mul_pos (pow_pos (axialDoppler_pos hE hc0) _) (hf 0 hc0).1
    have hf' : ∀ c ∈ uIcc (-1 : ℝ) 1,
        f.1 c = γ ^ 2 * axialRedraw f.1 * (1 / (E - q * c) ^ 2) := by
      intro c hc
      have hle : (-1 : ℝ) ≤ 1 := by norm_num
      rw [uIcc_of_le hle] at hc
      field_simp [(axialDoppler_pos hE hc).ne']
      simpa only [mul_comm (f.1 c)] using hd c hc
    have hr : axialRedraw f.1 = (γ ^ 2 * axialRedraw f.1) / (E ^ 2 - q ^ 2) := calc
      _ = axialRedraw (fun c => γ ^ 2 * axialRedraw f.1 * (1 / (E - q * c) ^ 2)) := by
        unfold axialRedraw
        congr 1
        exact intervalIntegral.integral_congr hf'
      _ = _ := by
        unfold axialRedraw at *
        rw [intervalIntegral.integral_const_mul]
        have h := axialRedraw_reciprocal_square hE
        unfold axialRedraw at h
        rw [mul_left_comm, h]
        ring
    have hrpos : 0 < axialRedraw f.1 :=
      pos_of_mul_pos_right hmass (sq_nonneg γ)
    have hdiff : 0 < E ^ 2 - q ^ 2 := by
      have hp : 0 < E - q := by linarith only [hE, le_abs_self q]
      have hn : 0 < E + q := by linarith only [hE, neg_le_abs q]
      nlinarith only [mul_pos hp hn]
    have heq := (eq_div_iff hdiff.ne').mp hr
    exact mul_left_cancel₀ hrpos.ne' (by simpa only [mul_comm (γ ^ 2)] using heq)
  · intro hmass
    exact ⟨axialEigenfunction γ E q, axialEigenfunction_isPositive hγ hE hmass⟩
