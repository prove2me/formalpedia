-- Prove2me | solution 1 for Arxiv1801_00461.model_case_x_zero
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:34:41.979258+00:00
-- url     : https://prove2.me/submissions/ac1ef60a-5612-45fd-8181-b5a9efea7dc8

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_39.hex_c9.Thm_Arxiv1801_00461_model_apparent_conductivity_deviation

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma pvRegion_measurable (ω δ : ℝ) : MeasurableSet (pvRegion ω δ) := by
  unfold pvRegion
  exact (measurableSet_lt measurable_const (measurable_id.sub measurable_const).abs).inter
    ((measurableSet_lt measurable_const measurable_id.abs).inter
      (measurableSet_lt measurable_id.abs measurable_const))

private lemma mem_pvRegion_neg {ω δ a : ℝ} :
    a ∈ pvRegion (-ω) δ ↔ -a ∈ pvRegion ω δ := by
  simp only [pvRegion, Set.mem_ofPred_eq, sub_neg_eq_add, abs_neg]
  have h : |-a - ω| = |a + ω| := by
    rw [show -a - ω = -(a + ω) by ring, abs_neg]
  rw [h]

private lemma hasHilbert_neg_of_odd {f : ℝ → ℝ} (hodd : ∀ a, f (-a) = -f a) {ω v : ℝ}
    (h : HasHilbert f ω v) : HasHilbert f (-ω) v := by
  have heq_ind : ∀ δ a, (pvRegion (-ω) δ).indicator (fun x => f x / (x - -ω)) a =
      (pvRegion ω δ).indicator (fun x => f x / (x - ω)) (-a) := by
    intro δ a
    by_cases ha : a ∈ pvRegion (-ω) δ
    · have hna : -a ∈ pvRegion ω δ := mem_pvRegion_neg.mp ha
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem hna, hodd a]
      have hden : -a - ω = -(a - -ω) := by ring
      rw [hden, div_eq_mul_inv, div_eq_mul_inv, inv_neg]
      ring
    · have hna : -a ∉ pvRegion ω δ := fun h' => ha (mem_pvRegion_neg.mpr h')
      rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hna]
  constructor
  · filter_upwards [h.1] with δ hδ
    rw [← integrable_indicator_iff (pvRegion_measurable (-ω) δ)]
    have hcomp : Integrable (fun a => (pvRegion ω δ).indicator (fun x => f x / (x - ω)) (-a)) :=
      ((integrable_indicator_iff (pvRegion_measurable ω δ)).mpr hδ).comp_neg
    refine hcomp.congr (Filter.Eventually.of_forall fun a => (heq_ind δ a).symm)
  · refine h.2.congr' (Filter.Eventually.of_forall fun δ => ?_)
    unfold hilbertTrunc
    congr 1
    rw [← integral_indicator (pvRegion_measurable ω δ),
      ← integral_indicator (pvRegion_measurable (-ω) δ)]
    have hmp : MeasurePreserving (fun a : ℝ => -a) (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hcomp := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun a => (pvRegion ω δ).indicator (fun x => f x / (x - ω)) a)
    rw [← hcomp]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => (heq_ind δ a).symm)

private lemma omegaEpsDev_odd (eps0 kappa x a : ℝ) :
    omegaEpsDev eps0 kappa x (-a) = -omegaEpsDev eps0 kappa x a := by
  unfold omegaEpsDev epsModel
  rw [abs_neg]
  ring

private lemma tendsto_kernelTrunc_zero :
    Tendsto (kernelTrunc 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖kernelTrunc 0 δ‖ ≤ δ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < 1 / 2 := hδ.2
    have ha_le : δ ≤ 1 / (1 + δ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h1m_le : 1 - δ ≤ 1 / (1 + δ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hinv_upper : (∫ y in (1 + δ)..(1 / δ), 1 / ((y ^ 2 - 1) * y ^ (0 : ℝ))) =
        ∫ t in δ..(1 / (1 + δ)), 1 / (1 - t ^ 2) := by
      have hderiv : ∀ t ∈ Set.uIcc δ (1 / (1 + δ)), HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := by
        intro t ht
        rw [Set.uIcc_of_le ha_le] at ht
        exact hasDerivAt_inv (by linarith [ht.1])
      have hcont_d : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.uIcc δ (1 / (1 + δ))) := by
        rw [Set.uIcc_of_le ha_le]
        intro t ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).neg.continuousWithinAt
      have hcont_f : ContinuousOn (fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ (0 : ℝ)))
          ((fun s : ℝ => s⁻¹) '' Set.uIcc δ (1 / (1 + δ))) := by
        intro y hy
        rcases hy with ⟨t, ht, rfl⟩
        rw [Set.uIcc_of_le ha_le] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by rw [div_lt_one (by linarith)]; linarith)
        have hgt1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
        have hden : (t⁻¹) ^ 2 - 1 ≠ 0 := by nlinarith
        simp only [Real.rpow_zero, mul_one]
        exact (continuousAt_const.div ((continuousAt_id.pow 2).sub continuousAt_const) hden).continuousWithinAt
      have hsub := intervalIntegral.integral_comp_mul_deriv' (a := δ) (b := 1 / (1 + δ))
        (f := fun s : ℝ => s⁻¹) (f' := fun s : ℝ => -(s ^ 2)⁻¹)
        (g := fun y : ℝ => 1 / ((y ^ 2 - 1) * y ^ (0 : ℝ))) hderiv hcont_d hcont_f
      have hinv1 : (1 / (1 + δ))⁻¹ = 1 + δ := by field_simp
      have hinv2 : δ⁻¹ = 1 / δ := (one_div δ).symm
      rw [hinv1, hinv2, intervalIntegral.integral_symm (1 + δ) (1 / δ)] at hsub
      dsimp only [Function.comp_apply] at hsub
      have heq : (∫ t in δ..(1 / (1 + δ)), (1 / (((t⁻¹) ^ 2 - 1) * (t⁻¹) ^ (0 : ℝ))) * -(t ^ 2)⁻¹) =
          -(∫ t in δ..(1 / (1 + δ)), 1 / (1 - t ^ 2)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le ha_le] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by rw [div_lt_one (by linarith)]; linarith)
        have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
        have htnz : t ≠ 0 := ht0.ne'
        simp only [Real.rpow_zero, mul_one]
        field_simp
      linarith
    have hcont_pos : ∀ a b : ℝ, 0 < a → b < 1 → a ≤ b →
        IntervalIntegrable (fun t : ℝ => 1 / (1 - t ^ 2)) volume a b := by
      intro a b ha hb hab
      refine ContinuousOn.intervalIntegrable_of_Icc hab fun t ht => ?_
      have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb
      have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
      exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hden).continuousWithinAt
    have hkt_eq : kernelTrunc 0 δ = ∫ t in (1 - δ)..(1 / (1 + δ)), 1 / (1 - t ^ 2) := by
      unfold kernelTrunc
      rw [hinv_upper]
      have hi1 := hcont_pos δ (1 - δ) hδ0 (by linarith) (by linarith)
      have hi2 := hcont_pos (1 - δ) (1 / (1 + δ)) (by linarith) (by rw [div_lt_one (by linarith)]; linarith) h1m_le
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hcancel : (∫ y in δ..(1 - δ), 1 / ((y ^ 2 - 1) * y ^ (0 : ℝ))) =
          -(∫ t in δ..(1 - δ), 1 / (1 - t ^ 2)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [Real.rpow_zero, mul_one]
        have hneg : t ^ 2 - 1 = -(1 - t ^ 2) := by ring
        rw [hneg, div_eq_mul_inv, div_eq_mul_inv, inv_neg]
        ring
      rw [hcancel]
      ring
    rw [hkt_eq]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - δ) (b := 1 / (1 + δ))
      (C := (1 + δ) / δ) (f := fun t : ℝ => 1 / (1 - t ^ 2)) ?_
    · rw [abs_of_nonneg (sub_nonneg.mpr h1m_le)] at hnorm
      have hlen : 1 / (1 + δ) - (1 - δ) = δ ^ 2 / (1 + δ) := by field_simp; ring
      rw [hlen] at hnorm
      have hsimp : (1 + δ) / δ * (δ ^ 2 / (1 + δ)) = δ := by
        have h1 : 1 + δ ≠ 0 := by linarith
        have h2 : δ ≠ 0 := hδ0.ne'
        field_simp
      rwa [hsimp] at hnorm
    · intro t ht
      rw [Set.uIoc_of_le h1m_le] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1mt : δ / (1 + δ) ≤ 1 - t := by
        have : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp; ring
        linarith [ht.2]
      have h1mt2 : δ / (1 + δ) ≤ 1 - t ^ 2 := by
        have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
        have hpos : 0 < δ / (1 + δ) := by positivity
        rw [hfac]
        nlinarith [ht_pos, h1mt, hpos]
      have h1mt2_pos : 0 < 1 - t ^ 2 := lt_of_lt_of_le (by positivity) h1mt2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc 1 / (1 - t ^ 2) ≤ 1 / (δ / (1 + δ)) := one_div_le_one_div_of_le (by positivity) h1mt2
        _ = (1 + δ) / δ := one_div_div δ (1 + δ)
  exact squeeze_zero_norm' hbound (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem solution (eps0 kappa : ℝ) (heps0 : 0 < eps0) (hkappa : 0 ≤ kappa) :
    Tendsto (kernelTrunc 0) (𝓝[>] 0) (𝓝 0) ∧ kappaOne kappa 0 = 0 ∧
    (∀ ω : ℝ, ω ≠ 0 → HasHilbert (omegaEpsDev eps0 kappa 0) ω 0) ∧
    (0 < kappa → ∀ ω : ℝ, 0 < ω →
      Complex.arg ((appCondDevModel eps0 kappa 0 ω : ℂ) +
        Complex.I * omegaEpsDev eps0 kappa 0 ω) = Real.pi / 2) ∧
    (0 < kappa → ∀ ω : ℝ, ω < 0 →
      Complex.arg ((appCondDevModel eps0 kappa 0 ω : ℂ) +
        Complex.I * omegaEpsDev eps0 kappa 0 ω) = -(Real.pi / 2)) := by
  have hkt0 : Tendsto (kernelTrunc 0) (𝓝[>] 0) (𝓝 0) := tendsto_kernelTrunc_zero
  have hk1 : kappaOne kappa 0 = 0 := by
    unfold kappaOne
    rw [hkt0.limUnder_eq, mul_zero]
  have hH_all : ∀ ω : ℝ, ω ≠ 0 → HasHilbert (omegaEpsDev eps0 kappa 0) ω 0 := by
    have hm12 := (model_apparent_conductivity_deviation eps0 kappa 0 heps0 hkappa
      (by norm_num) (by norm_num)).2
    intro ω hω
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · have h := hasHilbert_neg_of_odd (omegaEpsDev_odd eps0 kappa 0) (hm12 (-ω) (neg_pos.mpr hneg))
      rw [neg_neg, hk1, zero_div] at h
      exact h
    · have h := hm12 ω hpos
      rw [hk1, zero_div] at h
      exact h
  refine ⟨hkt0, hk1, hH_all, ?_, ?_⟩
  · intro hkpos ω hω
    have hcond : appCondDevModel eps0 kappa 0 ω = 0 := by
      unfold appCondDevModel hilbert
      rw [(hH_all ω hω.ne').2.limUnder_eq, neg_zero]
    have hdev_pos : 0 < omegaEpsDev eps0 kappa 0 ω := by
      unfold omegaEpsDev epsModel
      rw [add_sub_cancel_left]
      have : 0 < |ω| ^ ((2 : ℝ) + 0) := Real.rpow_pos_of_pos (abs_pos.mpr hω.ne') _
      positivity
    rw [hcond, Complex.ofReal_zero, zero_add, mul_comm, Complex.arg_real_mul Complex.I hdev_pos,
      Complex.arg_I]
  · intro hkpos ω hω
    have hcond : appCondDevModel eps0 kappa 0 ω = 0 := by
      unfold appCondDevModel hilbert
      rw [(hH_all ω hω.ne).2.limUnder_eq, neg_zero]
    have hdev_neg : omegaEpsDev eps0 kappa 0 ω < 0 := by
      unfold omegaEpsDev epsModel
      rw [add_sub_cancel_left]
      have h1 : 0 < kappa / |ω| ^ ((2 : ℝ) + 0) :=
        div_pos hkpos (Real.rpow_pos_of_pos (abs_pos.mpr hω.ne) _)
      nlinarith
    have hpos : 0 < -omegaEpsDev eps0 kappa 0 ω := neg_pos.mpr hdev_neg
    rw [hcond, Complex.ofReal_zero, zero_add]
    have hrew : Complex.I * (omegaEpsDev eps0 kappa 0 ω : ℂ) =
        ((-omegaEpsDev eps0 kappa 0 ω : ℝ) : ℂ) * (-Complex.I) := by
      push_cast
      ring
    rw [hrew, Complex.arg_real_mul (-Complex.I) hpos, Complex.arg_neg_I]
