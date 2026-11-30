-- Prove2me | solution 1 for FoundationsML.ModelSelection.zhang_constants_hinge_exp_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:48:52.07615+00:00
-- url     : https://prove2.me/submissions/dfaa9e55-c106-4315-812c-75ccf11bdfc5

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Theorems.hex_9b.hex_e3.Thm_FoundationsML_ModelSelection_exp_phi_loss_pointwise_min
import Theorems.hex_ea.hex_bc.Thm_FoundationsML_ModelSelection_hinge_phi_loss_pointwise_min

open FoundationsML.ModelSelection

theorem solution :
    (∀ c : ℝ, 0 ≤ c → c < 1 / 2 → ∃ η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ u : ℝ,
      (∀ v, PhiLossPointwise (fun _ : Unit => η₀) (fun t => max 0 (1 + t)) () u ≤
        PhiLossPointwise (fun _ : Unit => η₀) (fun t => max 0 (1 + t)) () v) ∧
      c ^ (1 : ℝ) * (PhiLossPointwise (fun _ : Unit => η₀) (fun t => max 0 (1 + t)) () 0 -
        PhiLossPointwise (fun _ : Unit => η₀) (fun t => max 0 (1 + t)) () u) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (1 : ℝ)) ∧
    (∀ c : ℝ, 0 ≤ c → c < 1 / Real.sqrt 2 → ∃ η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ u : ℝ,
      (∀ v, PhiLossPointwise (fun _ : Unit => η₀) Real.exp () u ≤
        PhiLossPointwise (fun _ : Unit => η₀) Real.exp () v) ∧
      c ^ (2 : ℝ) * (PhiLossPointwise (fun _ : Unit => η₀) Real.exp () 0 -
        PhiLossPointwise (fun _ : Unit => η₀) Real.exp () u) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (2 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro c hc0 hc
    obtain ⟨hlow, u, -, hu⟩ := hinge_phi_loss_pointwise_min 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, u, ?_, ?_⟩
    · intro v
      simp only [PhiLossPointwise]
      rw [hu]; exact hlow v
    · simp only [PhiLossPointwise, BayesScore, Real.rpow_one]
      rw [hu]
      norm_num
      exact hc
  · intro c hc0 hc
    have hc2 : c ^ 2 < 1 / 2 := by
      have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc c ^ 2 < (1 / Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ hc hc0 two_ne_zero
        _ = 1 / 2 := h2
    set a : ℝ := max 0 (4 * c ^ 2 - 1) with ha
    have ha0 : 0 ≤ a := le_max_left _ _
    have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
    have hac : 4 * c ^ 2 - 1 ≤ a := le_max_right _ _
    set b : ℝ := (1 + a) / 2 with hb
    have hb0 : 0 < b := by rw [hb]; linarith
    have hb1 : b < 1 := by rw [hb]; linarith
    have hbb : 0 < 1 - b ^ 2 := by nlinarith
    set t : ℝ := Real.sqrt (1 - b ^ 2) / 2 with ht
    have htsq : t ^ 2 = (1 - b ^ 2) / 4 := by
      rw [ht, div_pow, Real.sq_sqrt hbb.le]; norm_num
    have ht0 : 0 < t := by rw [ht]; exact div_pos (Real.sqrt_pos.mpr hbb) (by norm_num)
    have ht1 : t < 1 / 2 := by nlinarith
    set η₀ : ℝ := 1 / 2 + t with hη
    have hη0 : 0 < η₀ := by linarith
    have hη1 : η₀ < 1 := by linarith
    obtain ⟨hlow, hval⟩ := exp_phi_loss_pointwise_min η₀ hη0 hη1
    have hsqrt : Real.sqrt (η₀ * (1 - η₀)) = b / 2 := by
      have : η₀ * (1 - η₀) = (b / 2) ^ 2 := by rw [hη]; nlinarith
      rw [this, Real.sqrt_sq (by linarith)]
    refine ⟨η₀, ⟨hη0.le, hη1.le⟩, Real.log (η₀ / (1 - η₀)) / 2, ?_, ?_⟩
    · intro v
      simp only [PhiLossPointwise]
      rw [hval]; exact hlow v
    · simp only [PhiLossPointwise, BayesScore]
      rw [hval, hsqrt, Real.rpow_two, Real.rpow_two, sq_abs]
      simp only [neg_zero, Real.exp_zero, mul_one]
      have e : η₀ - 1 / 2 = t := by rw [hη]; ring
      rw [e, htsq]
      have h1b : 0 < 1 - b := by linarith
      have key : 4 * c ^ 2 < 1 + b := by linarith
      nlinarith
