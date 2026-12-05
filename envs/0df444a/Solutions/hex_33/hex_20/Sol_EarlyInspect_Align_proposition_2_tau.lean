-- Prove2me | solution 1 for EarlyInspect.Align.proposition_2_tau
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:33:09.181114+00:00
-- url     : https://prove2.me/submissions/8c795a17-d7c2-4aef-838b-6d149a6678d3

import Mathlib
import Definitions.hex_1c.hex_16.Def_InventoryControl_newsboy
import Definitions.hex_cb.hex_0b.Def_EarlyInspect_Align_Model

open Filter Topology EarlyInspect.Align

theorem solution (co cu μ₁ σ₁ μ₂ σ₂ zhat : ℝ) (hco : 0 < co) (hcu : 0 < cu)
    (hσ₂ : 0 < σ₂) (hσ : σ₂ < σ₁) (hk : μ₁ / σ₁ < μ₂ / σ₂)
    (hzhat : Φ zhat = cu / (co + cu)) (hS : 0 ≤ μ₁ + zhat * σ₁) :
    (∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ inspectionLHS (μ₁ / σ₁) (μ₂ / σ₂) zhat τ = σ₂ / σ₁) ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 → inspectionLHS (μ₁ / σ₁) (μ₂ / σ₂) zhat τ = σ₂ / σ₁ →
        incentiveM μ₁ σ₁ zhat τ = incentiveM μ₂ σ₂ zhat τ := by
  have hσ₁ : 0 < σ₁ := hσ₂.trans hσ
  set k₁ := μ₁ / σ₁ with hk₁
  set k₂ := μ₂ / σ₂ with hk₂
  have hk₁z : 0 ≤ k₁ + zhat := by
    rw [hk₁, div_add' _ _ _ hσ₁.ne']; exact div_nonneg (by linarith) hσ₁.le
  have hr : 0 < σ₂ / σ₁ := div_pos hσ₂ hσ₁
  have hr1 : σ₂ / σ₁ < 1 := (div_lt_one hσ₁).2 hσ
  refine ⟨?_, ?_⟩
  · -- numerator h, with h 0 = (k₂ - k₁)(k₁ + k₂ + 2ẑ) > 0
    set h : ℝ → ℝ := fun τ => (k₂ * (1 - τ) + zhat) ^ 2 - (k₁ * (1 - τ) + zhat) ^ 2 with hh
    have hcont : Continuous h := by rw [hh]; fun_prop
    have h0 : 0 < h 0 := by
      simp only [hh, sub_zero, mul_one]
      nlinarith
    have htend : Tendsto (fun τ => h τ * (2 * τ)⁻¹) (𝓝[>] 0) atTop := by
      apply Tendsto.pos_mul_atTop h0 (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have : Tendsto (fun τ : ℝ => 2 * τ) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact ((by fun_prop : Continuous fun τ : ℝ => 2 * τ).tendsto' 0 0 (by simp)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          exact mul_pos two_pos (Set.mem_Ioi.mp hτ)
      exact tendsto_inv_nhdsGT_zero.comp this
    have hF : Tendsto (fun τ => inspectionLHS k₁ k₂ zhat τ) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun τ => -(h τ * (2 * τ)⁻¹)) (𝓝[>] 0) atBot := tendsto_neg_atTop_atBot.comp htend
      refine (Real.tendsto_exp_atBot.comp this).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      simp only [Function.comp, inspectionLHS, hh]
      congr 1
      have : (τ:ℝ) ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hτ)
      field_simp
    have e1 : ∀ᶠ τ in 𝓝[>] (0:ℝ), inspectionLHS k₁ k₂ zhat τ < σ₂ / σ₁ := hF.eventually (gt_mem_nhds hr)
    have e2 : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨τ₀, hτ₀lt, hτ₀pos', hτ₀1'⟩ := (e1.and e2).exists
    have hcontOn : ContinuousOn (fun τ => inspectionLHS k₁ k₂ zhat τ) (Set.Icc τ₀ 1) := by
      unfold inspectionLHS
      apply ContinuousOn.rexp
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx; exact ne_of_gt (lt_of_lt_of_le hτ₀pos' hx.1)
    have hF1 : inspectionLHS k₁ k₂ zhat 1 = 1 := by simp [inspectionLHS]
    obtain ⟨τ, hτI, hτeq⟩ := intermediate_value_Icc hτ₀1'.le hcontOn
      ⟨hτ₀lt.le, by rw [hF1]; exact hr1.le⟩
    refine ⟨τ, lt_of_lt_of_le hτ₀pos' hτI.1, lt_of_le_of_ne hτI.2 ?_, hτeq⟩
    rintro rfl
    simp only [hF1] at hτeq
    exact absurd hτeq.symm hr1.ne
  · intro τ hτ _ heq
    have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
    have hφ : ∀ x, φ x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      intro x; simp [φ, ProbabilityTheory.gaussianPDFReal_def]
    have hφpos : ∀ x, 0 < φ x := fun x => by rw [hφ]; positivity
    have key : φ ((k₂ * (1 - τ) + zhat) / Real.sqrt τ) =
        inspectionLHS k₁ k₂ zhat τ * φ ((k₁ * (1 - τ) + zhat) / Real.sqrt τ) := by
      rw [hφ, hφ, inspectionLHS, mul_left_comm, ← Real.exp_add]
      congr 2
      rw [div_pow, div_pow, Real.sq_sqrt hτ.le]
      field_simp
      ring
    unfold incentiveM
    rw [← hk₁, ← hk₂, key, heq]
    have := hφpos ((k₁ * (1 - τ) + zhat) / Real.sqrt τ)
    field_simp
