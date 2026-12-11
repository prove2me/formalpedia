-- Prove2me | solution 1 for SingularityLab.Analysis.LocalFlowData.Y_estimate
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:21:33.110752+00:00
-- url     : https://prove2.me/submissions/1654c9b7-a4a4-4523-805a-183311799cef

import Mathlib
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Theorems.hex_d3.hex_9e.Thm_SingularityLab_Analysis_norm_le_sym

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis

section




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]





namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}





/-- `‖Y x t‖ ≤ e^{CT}`. -/
private theorem norm_Y_le (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖Y x t‖ ≤ Real.exp (C * T) := by
  have h := norm_le_sym (r := Y x) (r' := fun s => (fderiv ℝ f (α x s)).comp (Y x s))
    (δ := 1) (η := 0) D.hT.le zero_le_one D.hC le_rfl (D.Yderiv x hx)
    (fun s hs => by
      simp only [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (D.hCb _ (D.mem x hx s hs)) (norm_nonneg _)))
    (by rw [D.Yinit x hx]; exact ContinuousLinearMap.norm_id_le) t ht
  simpa using h

/-- Uniform continuity of `Df` on the compact ball. -/
private theorem unif_Df (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ u ∈ closedBall x₀ R, ∀ v ∈ closedBall x₀ R, dist u v < δ →
      ‖fderiv ℝ f u - fderiv ℝ f v‖ < θ := by
  have hDf : ContinuousOn (fderiv ℝ f) (closedBall x₀ R) :=
    (D.c1.continuousOn_fderiv_of_isOpen D.isOpen le_rfl).mono D.hRW
  have hu := (isCompact_closedBall x₀ R).uniformContinuousOn_of_continuous hDf
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu θ hθ
  exact ⟨δ, hδ, fun u hu v hv huv => by simpa [dist_eq_norm] using h u hu v hv huv⟩





/-- **Continuity of `Y` in the initial point**, uniform in time. -/
private theorem __p2m_sourceProof_faea4887bacc8fc8 (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖y - x‖ < δ →
      ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖Y y t - Y x t‖ ≤ θ := by
  set M := (T + 1) * Real.exp (C * T) * Real.exp (C * T) with hM
  have hMpos : 0 < M :=
    mul_pos (mul_pos (by linarith [D.hT]) (Real.exp_pos _)) (Real.exp_pos _)
  set θ₁ := θ / M
  have hθ₁ : 0 < θ₁ := div_pos hθ hMpos
  obtain ⟨δ₁, hδ₁, hu⟩ := D.unif_Df hθ₁
  refine ⟨δ₁ / ((L' : ℝ) + 1), div_pos hδ₁ (by positivity), fun x hx y hy hxy t ht => ?_⟩
  have hsmall : ∀ s ∈ Icc (t₀ - T) (t₀ + T), dist (α y s) (α x s) < δ₁ := fun s hs => by
    have h0 := (D.lip s hs).dist_le_mul y hy x hx
    have h1 : (L' : ℝ) * dist y x < δ₁ := by
      have hL1 : (0 : ℝ) < L' + 1 := by positivity
      rw [dist_eq_norm]
      calc (L' : ℝ) * ‖y - x‖ ≤ (L' + 1) * ‖y - x‖ := by gcongr; linarith
        _ < (L' + 1) * (δ₁ / (L' + 1)) := by gcongr
        _ = δ₁ := by field_simp
    exact lt_of_le_of_lt h0 h1
  set Δ : ℝ → F →L[ℝ] F := fun s => Y y s - Y x s
  set Δ' : ℝ → F →L[ℝ] F := fun s =>
    (fderiv ℝ f (α y s)).comp (Y y s) - (fderiv ℝ f (α x s)).comp (Y x s)
  have hΔd : ∀ s ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt Δ (Δ' s) (Icc (t₀ - T) (t₀ + T)) s :=
    fun s hs => (D.Yderiv y hy s hs).sub (D.Yderiv x hx s hs)
  have hΔb : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖Δ' s‖ ≤ C * ‖Δ s‖ + θ₁ * Real.exp (C * T) := by
    intro s hs
    have hsplit : Δ' s = (fderiv ℝ f (α x s)).comp (Δ s) +
        (fderiv ℝ f (α y s) - fderiv ℝ f (α x s)).comp (Y y s) := by
      simp only [Δ', Δ, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(fderiv ℝ f (α x s)).comp (Δ s)‖ ≤ C * ‖Δ s‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (D.hCb _ (D.mem x hx s hs)) (norm_nonneg _))
    have h2 : ‖(fderiv ℝ f (α y s) - fderiv ℝ f (α x s)).comp (Y y s)‖ ≤
        θ₁ * Real.exp (C * T) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hu _ (D.mem y hy s hs) _ (D.mem x hx s hs) (hsmall s hs)).le
          (D.norm_Y_le hy hs) (norm_nonneg _) hθ₁.le)
    linarith
  have hΔ0 : ‖Δ t₀‖ ≤ 0 := by simp [Δ, D.Yinit x hx, D.Yinit y hy]
  have hbound := norm_le_sym (r := Δ) (r' := Δ') D.hT.le le_rfl D.hC
    (by positivity) hΔd hΔb hΔ0 t ht
  calc ‖Y y t - Y x t‖ = ‖Δ t‖ := rfl
    _ ≤ (0 + θ₁ * Real.exp (C * T) * T) * Real.exp (C * T) := hbound
    _ ≤ θ := by
      have hθM : θ₁ * M = θ := div_mul_cancel₀ θ hMpos.ne'
      have he := Real.exp_pos (C * T)
      have hk : (0 + θ₁ * Real.exp (C * T) * T) * Real.exp (C * T) ≤ θ₁ * M := by
        rw [hM]
        nlinarith [mul_pos (mul_pos hθ₁ he) he]
      linarith

end LocalFlowData

end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_faea4887bacc8fc8) := @SingularityLab.Analysis.LocalFlowData.__p2m_sourceProof_faea4887bacc8fc8
