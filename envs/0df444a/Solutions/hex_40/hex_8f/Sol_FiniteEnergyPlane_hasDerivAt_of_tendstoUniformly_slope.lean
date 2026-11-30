-- Prove2me | solution 1 for FiniteEnergyPlane.hasDerivAt_of_tendstoUniformly_slope
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T23:21:33.745535+00:00
-- url     : https://prove2.me/submissions/92c5ac21-91d6-4d28-82f0-09711dfa14e5

import Mathlib



namespace FiniteEnergyPlane

open MeasureTheory Filter Topology intervalIntegral

/-- If `g : ℝ → E` is continuous, `α_j ≠ 0`, `α_j → 0`, and the difference quotients
`(g (· + α_j) - g) / α_j` converge uniformly on `ℝ` to `h`, then `g` has derivative `h β` at every `β`. -/
theorem hasDerivAt_of_tendstoUniformly_slope_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g h : ℝ → E) (hg : Continuous g) (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0)
    (hα : Tendsto α atTop (𝓝 0))
    (hq : TendstoUniformly (fun j β => (α j)⁻¹ • (g (β + α j) - g β)) h atTop) :
    ∀ β, HasDerivAt g (h β) β := by
  have hcF : ∀ j, Continuous (fun β => (α j)⁻¹ • (g (β + α j) - g β)) := fun j =>
    continuous_const.smul ((hg.comp (continuous_id.add continuous_const)).sub hg)
  have hh : Continuous h := hq.continuous (Frequently.of_forall hcF)
  -- slope of the primitive at a point
  have hslope : ∀ b : ℝ, Tendsto (fun j => (α j)⁻¹ • ∫ x in b..b + α j, g x) atTop (𝓝 (g b)) := by
    intro b
    have hd : HasDerivAt (fun t => ∫ x in b..t, g x) (g b) b :=
      integral_hasDerivAt_right (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _)
        hg.continuousAt
    have ht := (hasDerivAt_iff_tendsto_slope.mp hd)
    have hβ : Tendsto (fun j => b + α j) atTop (𝓝[≠] b) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j => ?_⟩
      · simpa using (tendsto_const_nhds (x := b)).add hα
      · simpa using hα0 j
    refine (ht.comp hβ).congr fun j => ?_
    simp [slope_def_module, Function.comp]
  have hint : ∀ a b : ℝ, g b - g a = ∫ x in a..b, h x := by
    intro a b
    have hL : Tendsto (fun j => ∫ x in a..b, (α j)⁻¹ • (g (x + α j) - g x)) atTop
        (𝓝 (∫ x in a..b, h x)) :=
      hq.tendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
        (Eventually.of_forall fun j => (hcF j).continuousOn)
    have hR : Tendsto (fun j => ∫ x in a..b, (α j)⁻¹ • (g (x + α j) - g x)) atTop
        (𝓝 (g b - g a)) := by
      refine ((hslope b).sub (hslope a)).congr fun j => ?_
      have hgi : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d => hg.intervalIntegrable _ _
      show _ = ∫ x in a..b, (α j)⁻¹ • (g (x + α j) - g x)
      have h1 : IntervalIntegrable (fun x => g (x + α j)) volume a b :=
        (hg.comp (continuous_add_right (α j))).intervalIntegrable _ _
      rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub h1 (hgi a b),
        intervalIntegral.integral_comp_add_right (fun x => g x),
        integral_interval_sub_interval_comm (hgi _ _) (hgi _ _) (hgi _ _),
        intervalIntegral.integral_symm a (a + α j), intervalIntegral.integral_symm b (b + α j),
        neg_sub_neg, smul_sub]
    exact tendsto_nhds_unique hR hL
  intro β
  have hd : HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, h x) (h β) β :=
    integral_hasDerivAt_right (hh.intervalIntegrable _ _) (hh.stronglyMeasurableAtFilter _ _)
      hh.continuousAt
  have : g = fun t => g 0 + ∫ x in (0 : ℝ)..t, h x := by
    funext t; rw [← hint 0 t]; abel
  rw [this]
  exact hd.const_add _

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g h : ℝ → E) (hg : Continuous g) (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0)
    (hα : Tendsto α atTop (𝓝 0))
    (hq : TendstoUniformly (fun j β => (α j)⁻¹ • (g (β + α j) - g β)) h atTop) :
    ∀ β, HasDerivAt g (h β) β :=
  hasDerivAt_of_tendstoUniformly_slope_aux g h hg α hα0 hα hq
