-- Prove2me | solution 1 for LEDPCount.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:34:28.523708+00:00
-- url     : https://prove2.me/submissions/1b9d19dc-7d3c-4867-9f3d-c9a90699815e

import Mathlib
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP

open MeasureTheory

lemma ledp29_lintegral_prod {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← ih (fun i ↦ μ i.succ) (fun i ↦ f i.succ) (fun i ↦ hf _)]
          exact lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun i => μ i.succ) (f := f 0) (g := fun y : Fin n → ℝ => ∏ i, f i.succ (y i))
            (hf 0).aemeasurable (Finset.measurable_prod _ fun i _ ↦
              (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
      _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

theorem solution {𝒳 : Type*} (Adj : 𝒳 → 𝒳 → Prop) (t : ℕ) (f : 𝒳 → Fin t → ℝ) (ε Δ : ℝ)
    (hε : 0 < ε) (hΔ : 0 < Δ) (hf : ∀ x x', Adj x x' → ∑ i, |f x i - f x' i| ≤ Δ) :
    ContinualCounting.IsApproxDP Adj
      (fun x => (Measure.pi fun _ : Fin t => PrivLearn.Generic.laplace (Δ / ε)).map
        (fun z => f x + z)) ε 0 := by
  set b := Δ / ε with hb_def
  have hb : 0 < b := div_pos hΔ hε
  clear_value b
  set g : ℝ → ENNReal := fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) with hg_def
  have hgm : Measurable g := by fun_prop
  have hlap : PrivLearn.Generic.laplace b = volume.withDensity g := rfl
  have : SigmaFinite (PrivLearn.Generic.laplace b) := by
    unfold PrivLearn.Generic.laplace; infer_instance
  set D : (Fin t → ℝ) → ENNReal := fun z => ∏ i, g (z i) with hD_def
  have hDm : Measurable D := Finset.measurable_prod _ fun i _ => hgm.comp (measurable_pi_apply i)
  have hν : Measure.pi (fun _ : Fin t => PrivLearn.Generic.laplace b) = volume.withDensity D := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
      ledp29_lintegral_prod _ _ (fun _ => hgm)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hlap, withDensity_apply _ (hs i)]
  -- the law of `a + Z` evaluated on `S`
  have hM : ∀ (a : Fin t → ℝ) (S : Set (Fin t → ℝ)), MeasurableSet S →
      ((Measure.pi fun _ : Fin t => PrivLearn.Generic.laplace b).map (fun z => a + z)) S =
        ∫⁻ y, S.indicator (fun y => D (y - a)) y := by
    intro a S hS
    have hT : Measurable (fun z : Fin t → ℝ => a + z) := measurable_const_add a
    rw [Measure.map_apply hT hS, hν, withDensity_apply _ (hT hS), ← lintegral_indicator (hT hS)]
    rw [← lintegral_add_left_eq_self (fun y => S.indicator (fun y => D (y - a)) y) a]
    congr 1
    funext z
    by_cases h : a + z ∈ S <;> simp [Set.indicator, h]
  -- pointwise density ratio
  have hDexp : ∀ z : Fin t → ℝ,
      D z = ENNReal.ofReal (Real.exp (-(∑ i, |z i|) / b) / (2 * b) ^ t) := by
    intro z
    rw [hD_def]
    simp only [hg_def]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), Finset.prod_div_distrib,
      ← Real.exp_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 3
    simp [Finset.sum_div, neg_div]
  have hratio : ∀ a a' : Fin t → ℝ, ∑ i, |a i - a' i| ≤ Δ → ∀ y,
      D (y - a) ≤ ENNReal.ofReal (Real.exp ε) * D (y - a') := by
    intro a a' ha y
    rw [hDexp, hDexp, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have htri : ∑ i, |(y - a') i| ≤ ∑ i, |(y - a) i| + ∑ i, |a i - a' i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      calc |y i - a' i| = |(y i - a i) + (a i - a' i)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hεb : ε = Δ / b := by rw [hb_def]; field_simp
    rw [hεb, ← add_div, div_le_div_iff_of_pos_right hb]
    linarith
  intro x x' hxx' S hS
  simp only [ENNReal.ofReal_zero, add_zero]
  rw [hM _ S hS, hM _ S hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ S
  · simp only [Set.indicator_of_mem hy]
    exact hratio _ _ (hf x x' hxx') y
  · simp [Set.indicator_of_notMem hy]
