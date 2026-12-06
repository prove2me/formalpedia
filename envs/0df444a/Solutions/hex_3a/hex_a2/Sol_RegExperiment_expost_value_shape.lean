-- Prove2me | solution 1 for RegExperiment.expost_value_shape
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:28:23.749787+00:00
-- url     : https://prove2.me/submissions/36f4247b-af8f-48a2-a100-35f075c7f952

import Mathlib
import Definitions.hex_6c.hex_0f.Def_RegExperiment_Model

open RegExperiment

lemma regexp_roots' (P : Params) : r1 P < 0 ∧ 1 ≤ r2 P ∧ r1 P + r2 P = 1 := by
  have hl : 0 < lam₂ P := by
    unfold lam₂; have := P.μ₂_pos; have := P.ρ_pos; positivity
  have hq : 0 < 4 * P.r / lam₂ P := by have := P.r_pos; positivity
  have hs : 1 < Real.sqrt (1 + 4 * P.r / lam₂ P) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  unfold r1 r2
  refine ⟨by linarith, by linarith, by ring⟩

/-- `φ(x) = (a(eˣ − e^{r₁x}) + e^{r₁x} − 1)/(1 + k eˣ)` is strictly increasing on `[0, ∞)`. -/
lemma regexp_phi_mono (a r1 k : ℝ) (hr1 : r1 < 0) (ha : 0 < a) (hk : 0 < k)
    (har : a * (1 - r1) = -r1) :
    StrictMonoOn (fun x : ℝ => (a * (Real.exp x - Real.exp (r1 * x)) + Real.exp (r1 * x) - 1)
      / (1 + k * Real.exp x)) (Set.Ici 0) := by
  have hD : ∀ x : ℝ, 0 < 1 + k * Real.exp x := fun x => by
    have := Real.exp_pos x; positivity
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ =>
      (a * (Real.exp x - Real.exp (r1 * x)) + Real.exp (r1 * x) - 1) / (1 + k * Real.exp x))
      (((a * (Real.exp x - Real.exp (r1 * x) * r1) + Real.exp (r1 * x) * r1) * (1 + k * Real.exp x)
        - (a * (Real.exp x - Real.exp (r1 * x)) + Real.exp (r1 * x) - 1) * (k * Real.exp x))
        / (1 + k * Real.exp x) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (r1 * x)) (Real.exp (r1 * x) * r1) x := by
      have := ((hasDerivAt_id x).const_mul r1).exp
      simpa using this
    have hN := (((Real.hasDerivAt_exp x).sub h1).const_mul a).add h1 |>.sub_const 1
    have hDd := ((Real.hasDerivAt_exp x).const_mul k).const_add 1
    exact hN.div hDd (hD x).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    apply div_pos _ (by have := hD x; positivity)
    have hE : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    have hR : Real.exp (r1 * x) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hr1 hx)
    have hR0 := Real.exp_pos (r1 * x)
    have key : (a * (Real.exp x - Real.exp (r1 * x) * r1) + Real.exp (r1 * x) * r1) *
        (1 + k * Real.exp x) - (a * (Real.exp x - Real.exp (r1 * x)) + Real.exp (r1 * x) - 1) *
        (k * Real.exp x) = a * (Real.exp x - Real.exp (r1 * x)) +
          k * Real.exp x * (1 - Real.exp (r1 * x)) := by
      have : Real.exp (r1 * x) * r1 * (1 - a) = - a * Real.exp (r1 * x) := by
        linear_combination (Real.exp (r1 * x)) * har
      linear_combination (1 + k * Real.exp x) * this
    rw [key]
    have := mul_pos ha (sub_pos.mpr (hR.trans hE))
    have := mul_pos (mul_pos hk (Real.exp_pos x)) (sub_pos.mpr hR)
    linarith

theorem solution (P : Params) :
    (∀ σ : ℝ, σ ≤ RegExperiment.zstar P → RegExperiment.U2 P (P.vG, P.vB) σ (RegExperiment.zstar P) = 0) ∧
      (∀ σ : ℝ, RegExperiment.zstar P < σ → 0 < RegExperiment.U2 P (P.vG, P.vB) σ (RegExperiment.zstar P)) ∧
      StrictMonoOn (fun σ : ℝ => RegExperiment.U2 P (P.vG, P.vB) σ (RegExperiment.zstar P))
        (Set.Ioi (RegExperiment.zstar P)) := by
  obtain ⟨h1, h2, hs⟩ := regexp_roots' P
  have hvG := P.vG_pos; have hvB := P.vB_neg; have hr := P.r_pos
  have hr2 : 0 < r2 P := by linarith
  set a := -r1 P / r2 P with ha_def
  have ha : 0 < a := div_pos (by linarith) hr2
  have har : a * (1 - r1 P) = -r1 P := by
    rw [ha_def, show 1 - r1 P = r2 P by linarith]; field_simp
  set k := P.vB * r1 P / (P.vG * r2 P) with hk_def
  have hk : 0 < k := div_pos (mul_pos_of_neg_of_neg hvB h1) (by positivity)
  have hexpz : Real.exp (zstar P) = k := by
    unfold zstar
    have hpos : 0 < P.vG * r2 P / (P.vB * r1 P) :=
      div_pos (by positivity) (mul_pos_of_neg_of_neg hvB h1)
    rw [Real.exp_neg, Real.exp_log hpos, hk_def]; field_simp
  set φ := fun x : ℝ => (a * (Real.exp x - Real.exp (r1 P * x)) + Real.exp (r1 P * x) - 1)
      / (1 + k * Real.exp x) with hφ
  have hmono := regexp_phi_mono a (r1 P) k h1 ha hk har
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hU : ∀ σ, zstar P ≤ σ → U2 P (P.vG, P.vB) σ (zstar P) = (-P.vB / P.r) * φ (σ - zstar P) := by
    intro σ hσ
    have hnl : ¬ σ < zstar P := not_lt.mpr hσ
    simp only [U2, u2, psiPost, piG, piB, if_neg hnl, hφ]
    set x := σ - zstar P with hx
    have hEσ : Real.exp σ = k * Real.exp x := by
      rw [← hexpz, ← Real.exp_add, hx]; ring_nf
    have hE2 : Real.exp (-r2 P * x) = Real.exp (r1 P * x) / Real.exp x := by
      rw [← Real.exp_sub]; congr 1; rw [show r2 P = 1 - r1 P by linarith]; ring
    rw [hEσ, hE2, hk_def, ha_def]
    have := Real.exp_pos x
    have : r1 P ≠ 0 := h1.ne
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    rcases hσ.lt_or_eq with h | h
    · simp [U2, u2, psiPost, if_pos h]
    · rw [hU σ h.ge, h, sub_self, hφ0, mul_zero]
  · intro σ hσ
    rw [hU σ hσ.le]
    have : φ 0 < φ (σ - zstar P) :=
      hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    rw [hφ0] at this
    exact mul_pos (div_pos (by linarith) hr) this
  · intro σ hσ τ hτ hστ
    simp only
    rw [hU σ (le_of_lt hσ), hU τ (le_of_lt hτ)]
    have : φ (σ - zstar P) < φ (τ - zstar P) :=
      hmono (Set.mem_Ici.mpr (by simp at hσ; linarith)) (Set.mem_Ici.mpr (by simp at hτ; linarith))
        (by linarith)
    exact mul_lt_mul_of_pos_left this (div_pos (by linarith) hr)
