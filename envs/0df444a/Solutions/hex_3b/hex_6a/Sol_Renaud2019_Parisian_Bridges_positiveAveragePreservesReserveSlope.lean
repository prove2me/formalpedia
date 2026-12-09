-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.positiveAveragePreservesReserveSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:58:36.914572+00:00
-- url     : https://prove2.me/submissions/6528bade-bdae-4aee-bc28-0960311c898d

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (g ρ : ℝ → ℝ) (ε R α : ℝ) (hε : 0 < ε)
    (hρ : ∀ t ∈ Ioo (0:ℝ) ε, 0 ≤ ρ t)
    (hi : IntegrableOn ρ (Ioo 0 ε)) (hρ₁ : (∫ t in Ioo (0:ℝ) ε, ρ t) = 1)
    (hI : ∀ x, IntegrableOn (fun t => ρ t*g (x+t)) (Ioo 0 ε))
    (hg : Continuous g) (hDiff : ∀ x ∈ Ioo 0 (R+ε+1), DifferentiableAt ℝ g x)
    (hGrad : ∀ x ∈ Ioo 0 (R+ε+1), α ≤ deriv g x) :
    let G (x : ℝ) := ∫ t in Ioo 0 ε, ρ t*g (x+t)
    ∀ x ∈ Icc 0 R, DifferentiableAt ℝ G x → α ≤ deriv G x := by
  dsimp only
  let G (x : ℝ) := ∫ t in Ioo 0 ε, ρ t*g (x+t)
  let F (z : ℝ) := g z-α*z
  have H (z : ℝ) (hz : z ∈ Ioo 0 (R+ε+1)) : HasDerivAt F (deriv g z-α) z := by
    refine (hDiff z hz).hasDerivAt.sub ?_
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul α
  have hMon : MonotoneOn F (Ioo 0 (R+ε+1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (hg.sub (continuous_const.mul continuous_id)).continuousOn ?_ ?_
    · intro z hz
      exact (H z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [(H z (interior_subset hz)).deriv]
      exact sub_nonneg.mpr (hGrad z (interior_subset hz))
  intro x hx hG
  have hD := hG.hasDerivAt.tendsto_slope_zero_right
  apply ge_of_tendsto hD
  have hb : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioo 0 1 :=
    (nhdsGT_basis _).mem_iff.mpr ⟨1,zero_lt_one,subset_rfl⟩
  filter_upwards [hb] with h hh
  have hI₀ := hI x
  have hI₁ := hI (x+h)
  have he : G (x+h)-G x = ∫ t in Ioo 0 ε, (ρ t*g (x+h+t)-ρ t*g (x+t)) := by
    exact (integral_sub hI₁ hI₀).symm
  have hhF : α*h ≤ G (x+h)-G x := by
    rw [he,← mul_one (α*h), ← hρ₁, ← integral_const_mul]
    apply integral_mono_ae (hi.const_mul _) (hI₁.sub hI₀)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hu : x+t ∈ Ioo 0 (R+ε+1) := ⟨by linarith [hx.1,ht.1],by linarith [hx.2,ht.2]⟩
    have hv : x+h+t ∈ Ioo 0 (R+ε+1) := ⟨by linarith [hx.1,hh.1,ht.1],by linarith [hx.2,hh.2,ht.2]⟩
    have hF := hMon hu hv (by linarith [hh.1])
    have hG' : α*h ≤ g (x+h+t)-g (x+t) := by
      change g (x+t)-α*(x+t) ≤ g (x+h+t)-α*(x+h+t) at hF
      linarith
    calc
      _ = ρ t*(α*h) := mul_comm _ _
      _ ≤ ρ t*(g (x+h+t)-g (x+t)) := mul_le_mul_of_nonneg_left hG' (hρ t ht)
      _ = _ := by simp only [Pi.sub_apply]; ring
  change α ≤ h⁻¹*(G (x+h)-G x)
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hh.1).2 hhF
