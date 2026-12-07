-- Prove2me | solution 1 for OnlineReviewPricing.demand_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T13:56:57.904635+00:00
-- url     : https://prove2.me/submissions/678833e4-b178-4a03-b3d0-7e2e9aeb79a3

import Mathlib
import Definitions.hex_49.hex_64.Def_OnlineReviewPricing_priceOfDemand
import Definitions.hex_bd.hex_91.Def_OnlineReviewPricing_demand
import Definitions.hex_07.hex_cc.Def_OnlineReviewPricing_IsFluidPath
import Definitions.hex_12.hex_b8.Def_OnlineReviewPricing_IsDemandPath
import Definitions.hex_7e.hex_e0.Def_OnlineReviewPricing_fluidRevenue

open Filter Topology

namespace ORPDemandCoord

open OnlineReviewPricing

lemma ell_pos (x : ℝ) : 0 < ell x := by unfold ell; positivity

lemma ell_lt_one (x : ℝ) : ell x < 1 := by
  unfold ell; rw [div_lt_one (by positivity)]; linarith

lemma ell_mem (x : ℝ) : ell x ∈ Set.Ioo (0 : ℝ) 1 := ⟨ell_pos x, ell_lt_one x⟩

lemma continuous_ell : Continuous ell := by
  unfold ell
  exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) (fun x => by positivity)

lemma price_demand (μ μ₀ γ p n : ℝ) : priceOfDemand μ μ₀ γ (demand μ μ₀ γ p n) n = p := by
  unfold priceOfDemand demand ell
  set x := postMean μ μ₀ γ n - p with hx
  have he : 0 < Real.exp x := Real.exp_pos x
  have h : (1 - Real.exp x / (1 + Real.exp x)) / (Real.exp x / (1 + Real.exp x)) = Real.exp (-x) := by
    rw [Real.exp_neg]; field_simp; ring
  rw [h, Real.log_exp, hx]; ring

lemma demand_price (μ μ₀ γ l n : ℝ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) :
    demand μ μ₀ γ (priceOfDemand μ μ₀ γ l n) n = l := by
  obtain ⟨h0, h1⟩ := hl
  unfold priceOfDemand demand ell
  have hr : 0 < (1 - l) / l := div_pos (by linarith) h0
  have : postMean μ μ₀ γ n - (postMean μ μ₀ γ n + Real.log ((1 - l) / l)) =
      -Real.log ((1 - l) / l) := by ring
  rw [this, Real.exp_neg, Real.exp_log hr]
  have h1l : (1 - l) ≠ 0 := by linarith
  field_simp
  ring

lemma tendsto_postMean {F : Filter ℝ} {n : ℝ → ℝ} {μ μ₀ γ b : ℝ} (hγ : 0 < γ) (hb : 0 ≤ b)
    (hn : Tendsto n F (𝓝 b)) :
    Tendsto (fun s => postMean μ μ₀ γ (n s)) F (𝓝 (postMean μ μ₀ γ b)) := by
  unfold postMean
  have h : γ * b + 1 ≠ 0 := by positivity
  have h1 : Tendsto (fun s => γ * n s + 1) F (𝓝 (γ * b + 1)) := (hn.const_mul γ).add_const 1
  exact ((tendsto_const_nhds.div h1 h).mul tendsto_const_nhds).add
    (((hn.const_mul γ).div h1 h).mul tendsto_const_nhds)

lemma tendsto_demand {F : Filter ℝ} {p n : ℝ → ℝ} {μ μ₀ γ a b : ℝ} (hγ : 0 < γ) (hb : 0 ≤ b)
    (hp : Tendsto p F (𝓝 a)) (hn : Tendsto n F (𝓝 b)) :
    Tendsto (fun s => demand μ μ₀ γ (p s) (n s)) F (𝓝 (demand μ μ₀ γ a b)) := by
  unfold demand
  exact (continuous_ell.tendsto _).comp ((tendsto_postMean hγ hb hn).sub hp)

lemma tendsto_price {F : Filter ℝ} {l n : ℝ → ℝ} {μ μ₀ γ a b : ℝ} (hγ : 0 < γ) (hb : 0 ≤ b)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hl : Tendsto l F (𝓝 a)) (hn : Tendsto n F (𝓝 b)) :
    Tendsto (fun s => priceOfDemand μ μ₀ γ (l s) (n s)) F (𝓝 (priceOfDemand μ μ₀ γ a b)) := by
  unfold priceOfDemand
  have ha0 : a ≠ 0 := ha.1.ne'
  have hr : (1 - a) / a ≠ 0 := (div_pos (by linarith [ha.2]) ha.1).ne'
  have h1 : Tendsto (fun s => (1 - l s) / l s) F (𝓝 ((1 - a) / a)) :=
    (tendsto_const_nhds.sub hl).div hl ha0
  exact (tendsto_postMean hγ hb hn).add ((Real.continuousAt_log hr).tendsto.comp h1)

lemma n_right {n : ℝ → ℝ} {T t : ℝ} (hn : ContinuousOn n (Set.Icc 0 T)) (ht : t ∈ Set.Ico 0 T) :
    Tendsto n (𝓝[>] t) (𝓝 (n t)) :=
  (hn t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht)

lemma n_left {n : ℝ → ℝ} {T t : ℝ} (hn : ContinuousOn n (Set.Icc 0 T)) (ht : t ∈ Set.Ioc 0 T) :
    Tendsto n (𝓝[<] t) (𝓝 (n t)) :=
  (hn t (Set.Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ht)

end ORPDemandCoord

open OnlineReviewPricing ORPDemandCoord in
theorem solution (μ μ₀ γ T : ℝ) (hγ : 0 < γ) (hT : 0 < T) :
    (∀ p n, priceOfDemand μ μ₀ γ (demand μ μ₀ γ p n) n = p) ∧
    (∀ l n, l ∈ Set.Ioo (0 : ℝ) 1 → demand μ μ₀ γ (priceOfDemand μ μ₀ γ l n) n = l) ∧
    (∀ p n, IsFluidPath μ μ₀ γ T p n →
      IsDemandPath T (fun t => demand μ μ₀ γ (p t) (n t)) n ∧
        fluidRevenue μ μ₀ γ T p n =
          ∫ s in (0 : ℝ)..T, priceOfDemand μ μ₀ γ (demand μ μ₀ γ (p s) (n s)) (n s) *
            demand μ μ₀ γ (p s) (n s)) ∧
    (∀ l n, IsDemandPath T l n →
      IsFluidPath μ μ₀ γ T (fun t => priceOfDemand μ μ₀ γ (l t) (n t)) n ∧
        (∀ t ∈ Set.Icc 0 T, demand μ μ₀ γ (priceOfDemand μ μ₀ γ (l t) (n t)) (n t) = l t) ∧
        fluidRevenue μ μ₀ γ T (fun t => priceOfDemand μ μ₀ γ (l t) (n t)) n =
          ∫ s in (0 : ℝ)..T, priceOfDemand μ μ₀ γ (l s) (n s) * l s) := by
  refine ⟨price_demand μ μ₀ γ, demand_price μ μ₀ γ, ?_, ?_⟩
  · intro p n ⟨⟨A, hA, hcont, hR, hL⟩, hn, hn0, hint⟩
    have hnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ n t := fun t ht => by
      rw [hint t ht]
      exact intervalIntegral.integral_nonneg ht.1 (fun u _ => (ell_pos _).le)
    refine ⟨⟨⟨A, hA, ?_, ?_, ?_⟩, fun t _ => ell_mem _, ?_, ?_, hn, hn0, hint⟩, ?_⟩
    · intro t ht htA
      exact tendsto_demand hγ (hnn t ht) (hcont t ht htA) (hn t ht)
    · intro t ht
      obtain ⟨a, ha⟩ := hR t ht
      exact ⟨_, tendsto_demand hγ (hnn t (Set.Ico_subset_Icc_self ht)) ha (n_right hn ht)⟩
    · intro t ht
      obtain ⟨a, ha⟩ := hL t ht
      exact ⟨_, tendsto_demand hγ (hnn t (Set.Ioc_subset_Icc_self ht)) ha (n_left hn ht)⟩
    · intro t ht
      obtain ⟨a, ha⟩ := hR t ht
      exact ⟨_, ell_mem _, tendsto_demand hγ (hnn t (Set.Ico_subset_Icc_self ht)) ha (n_right hn ht)⟩
    · intro t ht
      obtain ⟨a, ha⟩ := hL t ht
      exact ⟨_, ell_mem _, tendsto_demand hγ (hnn t (Set.Ioc_subset_Icc_self ht)) ha (n_left hn ht)⟩
    · unfold fluidRevenue
      simp only [price_demand]
  · intro l n ⟨⟨A, hA, hcont, _, _⟩, hl01, hR, hL, hn, hn0, hint⟩
    have hnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ n t := fun t ht => by
      rw [hint t ht]
      exact intervalIntegral.integral_nonneg ht.1
        (fun u hu => (hl01 u ⟨hu.1, hu.2.trans ht.2⟩).1.le)
    have hdp : ∀ t ∈ Set.Icc 0 T,
        demand μ μ₀ γ (priceOfDemand μ μ₀ γ (l t) (n t)) (n t) = l t :=
      fun t ht => demand_price μ μ₀ γ _ _ (hl01 t ht)
    refine ⟨⟨⟨A, hA, ?_, ?_, ?_⟩, hn, hn0, ?_⟩, hdp, ?_⟩
    · intro t ht htA
      exact tendsto_price hγ (hnn t ht) (hl01 t ht) (hcont t ht htA) (hn t ht)
    · intro t ht
      obtain ⟨a, ha, hla⟩ := hR t ht
      exact ⟨_, tendsto_price hγ (hnn t (Set.Ico_subset_Icc_self ht)) ha hla (n_right hn ht)⟩
    · intro t ht
      obtain ⟨a, ha, hla⟩ := hL t ht
      exact ⟨_, tendsto_price hγ (hnn t (Set.Ioc_subset_Icc_self ht)) ha hla (n_left hn ht)⟩
    · intro t ht
      rw [hint t ht]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ht.1] at hu
      exact (hdp u ⟨hu.1, hu.2.trans ht.2⟩).symm
    · unfold fluidRevenue
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hT.le] at hu
      simp only [hdp u hu]
