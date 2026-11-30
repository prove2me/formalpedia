-- Prove2me | solution 1 for hasDerivAt_intervalIntegral_param
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:56:23.74332+00:00
-- url     : https://prove2.me/submissions/5c1feff0-1bd5-40cb-95e5-364ed456bed3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {G G' : ℝ → ℝ → ℂ} {ρ₀ δ : ℝ} (hδ : 0 < δ)
    (hG : ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ), Continuous (G ρ))
    (hG' : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) (Icc (ρ₀ - δ) (ρ₀ + δ) ×ˢ Icc 0 (2 * π)))
    (hd : ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ), ∀ θ, HasDerivAt (fun ρ => G ρ θ) (G' ρ θ) ρ) :
    HasDerivAt (fun ρ => ∫ θ in (0 : ℝ)..2 * π, G ρ θ) (∫ θ in (0 : ℝ)..2 * π, G' ρ₀ θ) ρ₀ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG'
  have hρ₀ : ρ₀ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ) := ⟨by linarith, by linarith⟩
  have hsub : uIoc (0 : ℝ) (2 * π) ⊆ Icc 0 (2 * π) := by
    rw [uIoc_of_le (by positivity)]; exact Ioc_subset_Icc_self
  have hcont0 : ContinuousOn (G' ρ₀) (Icc 0 (2 * π)) := by
    have : ContinuousOn (fun θ : ℝ => ((ρ₀, θ) : ℝ × ℝ)) (Icc 0 (2 * π)) := by fun_prop
    refine hG'.comp this fun θ hθ => ⟨⟨by linarith, by linarith⟩, hθ⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (bound := fun _ => C) (Ioo_mem_nhds hρ₀.1 hρ₀.2) ?_ ((hG ρ₀ hρ₀).intervalIntegrable _ _)
    ((hcont0.mono hsub).aestronglyMeasurable measurableSet_uIoc) ?_ intervalIntegrable_const
    ?_).2
  · filter_upwards [Ioo_mem_nhds hρ₀.1 hρ₀.2] with ρ hρ
    exact (hG ρ hρ).aestronglyMeasurable
  · refine Eventually.of_forall fun θ hθ ρ hρ => hC (ρ, θ) ⟨Ioo_subset_Icc_self hρ, hsub hθ⟩
  · exact Eventually.of_forall fun θ _ ρ hρ => hd ρ hρ θ
