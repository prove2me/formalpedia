-- Prove2me | solution 1 for BramsonQueueing.Fluid.Aux.primitive_good_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:44.216188+00:00
-- url     : https://prove2.me/submissions/6d0caf15-916f-4dfb-8181-fbc452e3a1fe

import Definitions.hex_1c.hex_13.Def_BramsonQueueing_Fluid_Primitives

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open BramsonQueueing.Fluid

namespace BQ3_PB

theorem renewal_good_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : PositiveIID Ω μ) : ∀ᵐ ω ∂μ, RenewalGood r ω := by
  let X : ℕ → Ω → ℝ := fun n ω => (r.beta n ω : ℝ)
  have hm : Measurable (fun x : ℝ≥0 => (x : ℝ)) := measurable_coe_nnreal_real
  have hind : ∀ i j : ℕ, i ≠ j → (X i) ⟂ᵢ[μ] (X j) := by
    intro i j hij
    exact (r.independent.indepFun hij).comp hm hm
  have hid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i => (r.identically_distributed i).comp hm
  have := strong_law_ae_real X r.finite_mean (fun i j hij => hind i j hij) hid
  filter_upwards [this] with ω hω
  unfold RenewalGood renewalSum renewalMean
  convert hω using 2 with n
  simp [X, NNReal.coe_sum]

theorem route_good_ae {K J : ℕ} {d : NetworkData K J} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (p : PrimitiveTriple d Ω μ) (k l : Fin K) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (routingCount p k l n ω : ℝ) / n)
      atTop (𝓝 (d.routing k l)) := by
  have hprob := p.probability
  let g : Option (Fin K) → ℝ := fun o => if o = some l then 1 else 0
  have hg : Measurable g := measurable_from_top
  let Y : ℕ → Ω → ℝ := fun n => g ∘ p.route k n
  have hYint : Integrable (Y 0) μ := by
    refine Integrable.of_bound (C := 1) ((hg.comp (p.route_measurable k 0)).aestronglyMeasurable) ?_
    refine Eventually.of_forall (fun ω => ?_)
    simp only [Y, g, Function.comp]
    split_ifs <;> simp
  have hYind : ∀ i j : ℕ, i ≠ j → (Y i) ⟂ᵢ[μ] (Y j) := fun i j hij =>
    ((p.route_independent k).indepFun hij).comp hg hg
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => (p.route_identically_distributed k i).comp hg
  have hE : ∫ ω, Y 0 ω ∂μ = d.routing k l := by
    have hset : MeasurableSet {ω | p.route k 0 ω = some l} :=
      (p.route_measurable k 0) (t := {some l}) (MeasurableSpace.measurableSet_top)
    have : Y 0 = Set.indicator {ω | p.route k 0 ω = some l} (1 : Ω → ℝ) := by
      funext ω; simp only [Y, g, Function.comp, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
    rw [this, integral_indicator_one hset, measureReal_def, p.route_law k l,
      ENNReal.toReal_ofReal (d.routing_nonneg k l)]
  have := strong_law_ae_real Y hYint (fun i j hij => hYind i j hij) hYid
  rw [hE] at this
  filter_upwards [this] with ω hω
  convert hω using 2 with n
  simp only [routingCount, Finset.natCast_card_filter, Y, g, Function.comp]

end BQ3_PB

theorem solution {K J : ℕ} {d : NetworkData K J} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (p : PrimitiveTriple d Ω μ) :
    ∀ᵐ ω ∂μ, PrimitiveGood p ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k, RenewalGood (p.xi k) ω := by
    rw [ae_all_iff]; intro k; exact BQ3_PB.renewal_good_ae _
  have h2 : ∀ᵐ ω ∂μ, ∀ k, RenewalGood (p.gamma k) ω := by
    rw [ae_all_iff]; intro k; exact BQ3_PB.renewal_good_ae _
  have h3 : ∀ᵐ ω ∂μ, ∀ k l, Tendsto (fun n : ℕ => (routingCount p k l n ω : ℝ) / n)
      atTop (𝓝 (d.routing k l)) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro l; exact BQ3_PB.route_good_ae p k l
  filter_upwards [h1, h2, h3] with ω a b c
  exact ⟨a, b, c⟩
