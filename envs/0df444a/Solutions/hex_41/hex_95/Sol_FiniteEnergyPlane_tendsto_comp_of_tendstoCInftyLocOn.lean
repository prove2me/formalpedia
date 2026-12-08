-- Prove2me | solution 1 for FiniteEnergyPlane.tendsto_comp_of_tendstoCInftyLocOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-08T06:32:48.268284+00:00
-- url     : https://prove2.me/submissions/1fb95882-3434-4715-a60b-1ff0bc2d9a7b

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_ed.hex_03.Thm_FiniteEnergyPlane_norm_sub_lt_of_tendstoCInftyLocOn
import Theorems.hex_56.hex_b8.Thm_FiniteEnergyPlane_norm_fderiv_sub_le_of_tendstoCInftyLocOn

open Filter Topology FiniteEnergyPlane

theorem solution {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ProperSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℕ → X → Y} {g : X → Y} {O : Set X} (hO : IsOpen O)
    (hc : JHolomorphic.TendstoCInftyLocOn f g O) (hg : ContDiffOn ℝ 1 g O)
    {x : ℕ → X} {x₀ : X} (hx₀ : x₀ ∈ O) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => f k (x k)) atTop (𝓝 (g x₀)) ∧
      Tendsto (fun k => fderiv ℝ (f k) (x k)) atTop (𝓝 (fderiv ℝ g x₀)) := by
  -- a compact neighbourhood `K` of `x₀` inside `O`, on which the convergence is uniform
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO x₀ hx₀
  set K := Metric.closedBall x₀ (r / 2)
  have hKO : K ⊆ O := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrO
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hxK : Tendsto x atTop (𝓝[K] x₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, hx (Metric.closedBall_mem_nhds _ (half_pos hr))⟩
  have hU0 : TendstoUniformlyOn f g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [norm_sub_lt_of_tendstoCInftyLocOn hc hKO hKc hε] with k hk y hy
    rw [dist_eq_norm, norm_sub_rev]
    exact hk y hy
  have hU1 : TendstoUniformlyOn (fun k => fderiv ℝ (f k)) (fderiv ℝ g) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [norm_fderiv_sub_le_of_tendstoCInftyLocOn hc hKO hKc (half_pos hε)]
      with k hk y hy
    rw [dist_eq_norm, norm_sub_rev]
    exact (hk y hy).trans_lt (half_lt_self hε)
  have hO₀ : O ∈ 𝓝 x₀ := hO.mem_nhds hx₀
  exact ⟨hU0.tendsto_comp (hg.continuousOn.continuousAt hO₀).continuousWithinAt hxK,
    hU1.tendsto_comp ((hg.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt hO₀).continuousWithinAt
      hxK⟩
