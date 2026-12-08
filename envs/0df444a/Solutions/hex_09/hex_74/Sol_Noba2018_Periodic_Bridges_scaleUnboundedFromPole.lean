-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scaleUnboundedFromPole
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:11:05.359994+00:00
-- url     : https://prove2.me/submissions/92c90988-d800-4fdc-80c0-9b86d339c94f

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (ψ W : ℝ → ℝ) (q φ c : ℝ) (hφ : 0 < φ) (hc : 0 ≤ c)
    (hψ : Tendsto ψ (𝓝[>] φ) (𝓝 q))
    (hdom : ∀ θ > φ, q < ψ θ)
    (hLap : ∀ θ > φ, IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W y) = (ψ θ-q)⁻¹) :
    ∃ x > 0, c < W x := by
  by_contra! h
  have ε : 0 < φ/(c+1) := div_pos hφ (by linarith)
  have hψ' : ∀ᶠ θ in 𝓝[>] φ, ψ θ < q+φ/(c+1) :=
    (tendsto_order.1 hψ).2 _ (by linarith)
  have hI : ∀ᶠ θ : ℝ in 𝓝[>] φ, θ ∈ Ioi φ := self_mem_nhdsWithin
  obtain ⟨θ,hθ,hSmall⟩ := (hI.and hψ').exists
  have hθ' : φ < θ := hθ
  have h0 := hφ.trans hθ'
  have hGap : 0 < ψ θ-q := sub_pos.2 (hdom θ hθ')
  have H := hLap θ hθ'
  have hi : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos h0) 0
  have hT : (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)) = θ⁻¹ := by
    simpa [div_eq_mul_inv] using (integral_exp_mul_Ioi (neg_neg_of_pos h0) 0)
  have hAe : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Real.exp (-θ*y)*W y ≤ Real.exp (-θ*y)*c := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun y hy => mul_le_mul_of_nonneg_left (h y hy) (Real.exp_nonneg _))
  have hB := integral_mono_ae H.1 (hi.mul_const c) hAe
  rw [H.2,integral_mul_const,hT,mul_comm,← div_eq_mul_inv,← one_div] at hB
  have hProd := (div_le_div_iff₀ hGap h0).1 hB
  have hSmall' : ψ θ - q < φ/(c+1) := by linarith
  have hLt := (lt_div_iff₀ (show 0 < c+1 by linarith)).1 hSmall'
  nlinarith
