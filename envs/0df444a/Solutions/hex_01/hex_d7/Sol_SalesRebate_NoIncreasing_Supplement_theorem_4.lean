-- Prove2me | solution 1 for SalesRebate.NoIncreasing.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:35:51.623977+00:00
-- url     : https://prove2.me/submissions/b52d14d1-aae9-4be5-ba7f-6e602160dfaa

import Mathlib
import Definitions.hex_a9.hex_72.Def_BlackScholesModel_Core
import Definitions.hex_65.hex_51.Def_SalesRebate_NoIncreasing_Setting
import Definitions.hex_26.hex_ae.Def_SalesRebate_NoIncreasing_Supplement_Problems

open SalesRebate
open SalesRebate.NoIncreasing
open SalesRebate.NoIncreasing.Supplement

open MeasureTheory ProbabilityTheory BlackScholesModel Filter Topology
set_option maxHeartbeats 0

theorem solution (M : Model) (hM : M.Valid) (p : ℝ) (hp : M.IsMarketPrice p) :
    (∃ rhat c, IsOptimalRC M p rhat c) ∧
      ∀ rhat c, IsOptimalRC M p rhat c → ∃ vL vH : ℝ,
        (∀ v, rhat v = rcProgram M p vL vH v) ∧
        (∫ w in vL..vH, stdNormalCDF ((w - c) / M.σε) * (stdNormalPDF ((M.θ - w) / M.σθ) / M.σθ)) /
            (stdNormalCDF ((vH - M.postMean c) / sigmaV M) -
              stdNormalCDF ((vL - M.postMean c) / sigmaV M)) =
          c * M.psi c / (1 + stdNormalCDF ((vL - M.postMean c) / sigmaV M) -
              stdNormalCDF ((vH - M.postMean c) / sigmaV M)) ∧
        vH - vL = M.tau * p ∧
        p = c + sigmaV M / M.tau *
          ((vH - M.postMean c) / sigmaV M * stdNormalCDF ((vH - M.postMean c) / sigmaV M) -
            (vL - M.postMean c) / sigmaV M * stdNormalCDF ((vL - M.postMean c) / sigmaV M) +
            stdNormalPDF ((vH - M.postMean c) / sigmaV M) -
            stdNormalPDF ((vL - M.postMean c) / sigmaV M)) := by
              (
              have hθ := hM.σθ_pos
              have hε := hM.σε_pos
              have hden : 0 < M.σε ^ 2 + M.σθ ^ 2 := by positivity
              have htau : 0 < M.tau := by unfold Model.tau; positivity
              have htau1 : M.tau < 1 := by
                unfold Model.tau; rw [div_lt_one hden]; nlinarith
              have hsv : 0 < sigmaV M := by
                unfold sigmaV Model.σv2; apply Real.sqrt_pos.mpr; positivity
              have hσ : 0 < M.σ := by unfold Model.σ; apply Real.sqrt_pos.mpr; positivity
              have hΦpos : ∀ x, 0 < stdNormalCDF x := by
                intro x
                unfold stdNormalCDF
                apply mul_pos (by positivity)
                rw [integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le)]
                · simp only [Function.support, ne_eq, Real.exp_ne_zero, not_false_eq_true, Set.ofPred_true,
                    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Iic]
                  exact WithTop.top_pos
                · exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).integrableOn.congr_fun
                    (fun z _ => by ring_nf) measurableSet_Iic
              have hΦderiv : ∀ x, HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
                intro x
                have hint : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
                  have := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
                  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
                  simp only; ring_nf
                have hcont : Continuous (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by fun_prop
                have heq : stdNormalCDF = fun u => (1 / Real.sqrt (2 * Real.pi)) *
                    ((∫ z in Set.Iic 0, Real.exp (-z ^ 2 / 2)) + ∫ z in (0:ℝ)..u, Real.exp (-z ^ 2 / 2)) := by
                  funext u
                  unfold stdNormalCDF
                  congr 1
                  rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
                  ring
                rw [heq]
                have hd := intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable (a := 0) (b := x))
                  hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
                have := (hd.const_add (∫ z in Set.Iic 0, Real.exp (-z ^ 2 / 2))).const_mul (1 / Real.sqrt (2 * Real.pi))
                simpa [stdNormalPDF] using this
              -- posterior expectations as standard-normal integrals
              have hcondStd : ∀ (f : ℝ → ℝ), Measurable f → ∀ x,
                  M.condReward f x = ∫ z, stdNormalPDF z * f (sigmaV M * z + M.postMean x) := by
                intro f hf x
                have hv : 0 ≤ M.σv2 := by unfold Model.σv2; positivity
                have hs2 : sigmaV M ^ 2 = M.σv2 := Real.sq_sqrt hv
                have hmeas : gaussianReal (M.postMean x) M.σv2.toNNReal =
                    Measure.map (fun z => sigmaV M * z + M.postMean x) (gaussianReal 0 1) := by
                  have hcomp : (fun z => sigmaV M * z + M.postMean x) =
                      (fun y => y + M.postMean x) ∘ (fun z => sigmaV M * z) := rfl
                  rw [hcomp, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
                    gaussianReal_map_const_mul, gaussianReal_map_add_const]
                  congr 1
                  · ring
                  · ext; simp [hs2, Real.toNNReal_of_nonneg hv]
                unfold Model.condReward Model.posterior
                rw [hmeas, integral_map (by fun_prop) hf.aestronglyMeasurable,
                  integral_gaussianReal_eq_integral_smul one_ne_zero]
                congr 1; funext z
                simp [gaussianPDFReal_def, stdNormalPDF, smul_eq_mul]
              -- the market price is positive
              have hp0 : 0 < p := by
                by_contra hneg
                push Not at hneg
                have h1 := hp 1 zero_le_one
                have h2 := hΦpos ((M.θ - 1) / M.σ)
                have h3 := hΦpos ((M.θ - p) / M.σ)
                nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg h3.le]
              have hrcRC : ∀ vL : ℝ,
                  (∀ v, rcProgram M p vL (vL + M.tau * p) v ∈ Set.Icc 0 p) ∧
                    IsRateConstrained M (rcProgram M p vL (vL + M.tau * p)) := by
                intro vL
                set f := rcProgram M p vL (vL + M.tau * p) with hf
                have htp : 0 < M.tau * p := mul_pos htau hp0
                have hform : f = fun v => max 0 (min p (p - (v - vL) / M.tau)) := by
                  funext v
                  simp only [hf, rcProgram]
                  split_ifs with h1 h2
                  · rw [min_eq_left, max_eq_right hp0.le]
                    have : (v - vL) / M.tau ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) htau.le
                    linarith
                  · have h3 : 0 ≤ (v - vL) / M.tau := div_nonneg (by linarith) htau.le
                    have h4 : (v - vL) / M.tau < p := by rw [div_lt_iff₀ htau]; linarith
                    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
                  · have h4 : p ≤ (v - vL) / M.tau := by rw [le_div_iff₀ htau]; linarith
                    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
                refine ⟨fun v => ?_, ?_⟩
                · rw [hform]; exact ⟨le_max_left _ _, max_le hp0.le (min_le_left _ _)⟩
                have hL : ∀ y, y < vL → f =ᶠ[𝓝 y] fun _ => p := by
                  intro y hy
                  filter_upwards [Iio_mem_nhds hy] with z hz
                  simp [hf, rcProgram, show z < vL from hz]
                have hMid : ∀ y, vL < y → y < vL + M.tau * p → f =ᶠ[𝓝 y] fun z => p - (z - vL) / M.tau := by
                  intro y hy1 hy2
                  filter_upwards [Ioo_mem_nhds hy1 hy2] with z hz
                  simp [hf, rcProgram, not_lt.mpr hz.1.le, hz.2]
                have hR : ∀ y, vL + M.tau * p < y → f =ᶠ[𝓝 y] fun _ => 0 := by
                  intro y hy
                  filter_upwards [Ioi_mem_nhds hy] with z hz
                  have hz' : vL + M.tau * p < z := hz
                  simp [hf, rcProgram, not_lt.mpr (show vL ≤ z by linarith), not_lt.mpr hz'.le]
                have hdL : ∀ y, y < vL → deriv f y = 0 := fun y hy => by
                  rw [(hL y hy).deriv_eq]; simp
                have hdM : ∀ y, vL < y → y < vL + M.tau * p → deriv f y = -(1 / M.tau) := fun y hy1 hy2 => by
                  rw [(hMid y hy1 hy2).deriv_eq]
                  have : HasDerivAt (fun z => p - (z - vL) / M.tau) (-(1 / M.tau)) y := by
                    have := ((hasDerivAt_id y).sub_const vL).div_const M.tau
                    simpa using (this.const_sub p)
                  exact this.deriv
                have hdR : ∀ y, vL + M.tau * p < y → deriv f y = 0 := fun y hy => by
                  rw [(hR y hy).deriv_eq]; simp
                refine ⟨{vL, vL + M.tau * p}, ⟨?_, fun a b => ?_, ?_, ?_⟩, ?_⟩
                · rw [hform]; fun_prop
                · exact (Set.toFinite _).subset Set.inter_subset_left
                · intro y hy
                  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
                  apply ContDiffAt.contDiffWithinAt
                  rcases lt_or_gt_of_ne hy.1 with h1 | h1
                  · exact contDiffAt_const.congr_of_eventuallyEq (hL y h1)
                  rcases lt_or_gt_of_ne hy.2 with h2 | h2
                  · exact (by fun_prop : ContDiffAt ℝ 1 (fun z => p - (z - vL) / M.tau) y).congr_of_eventuallyEq (hMid y h1 h2)
                  · exact contDiffAt_const.congr_of_eventuallyEq (hR y h2)
                · intro v hv
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
                  rcases hv with rfl | rfl
                  · refine ⟨0, -(1 / M.tau), ?_, ?_⟩
                    · refine tendsto_const_nhds.congr' ?_
                      filter_upwards [self_mem_nhdsWithin] with y hy using (hdL y hy).symm
                    · refine tendsto_const_nhds.congr' ?_
                      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show v < v + M.tau * p by linarith))] with y hy hy2 using (hdM y hy hy2).symm
                  · refine ⟨-(1 / M.tau), 0, ?_, ?_⟩
                    · refine tendsto_const_nhds.congr' ?_
                      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show vL < vL + M.tau * p by linarith))] with y hy hy2 using (hdM y hy2 hy).symm
                    · refine tendsto_const_nhds.congr' ?_
                      filter_upwards [self_mem_nhdsWithin] with y hy using (hdR y hy).symm
                · intro y hy
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
                  have h1t : 0 ≤ 1 / M.tau := by positivity
                  rcases lt_or_gt_of_ne hy.1 with h1 | h1
                  · rw [hdL y h1]; simpa using h1t
                  rcases lt_or_gt_of_ne hy.2 with h2 | h2
                  · rw [hdM y h1 h2, abs_neg, abs_of_nonneg h1t]
                  · rw [hdR y h2]; simpa using h1t
              have hlip : ∀ r : ℝ → ℝ, IsRateConstrained M r →
                  ∀ a b, |r b - r a| ≤ |b - a| / M.tau := by
                intro r hr a b
                obtain ⟨D, ⟨hc, hfin, hcd, -⟩, hbd⟩ := hr
                have hDc : D.Countable := by
                  have : D = ⋃ n : ℕ, D ∩ Set.Icc (-(n:ℝ)) n := by
                    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
                    constructor
                    · intro hx
                      obtain ⟨n, hn⟩ := exists_nat_ge |x|
                      exact ⟨n, hx, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
                    · rintro ⟨n, hx, -⟩; exact hx
                  rw [this]; exact Set.countable_iUnion fun n => (hfin _ _).countable
                have hnhds : ∀ x ∉ D, Dᶜ ∈ 𝓝 x := by
                  intro x hx
                  have hF := hfin (x - 1) (x + 1)
                  have : Set.Ioo (x - 1) (x + 1) ∩ (D ∩ Set.Icc (x - 1) (x + 1))ᶜ ⊆ Dᶜ := by
                    intro y ⟨hy1, hy2⟩ hyD
                    exact hy2 ⟨hyD, Set.Ioo_subset_Icc_self hy1⟩
                  refine Filter.mem_of_superset (Filter.inter_mem (Ioo_mem_nhds (by linarith) (by linarith))
                    (hF.isClosed.isOpen_compl.mem_nhds fun h => hx h.1)) this
                have hder : ∀ x ∉ D, HasDerivAt r (deriv r x) x := by
                  intro x hx
                  have := (hcd x hx).contDiffAt (hnhds x hx)
                  exact (this.differentiableAt (by norm_num)).hasDerivAt
                have hae : ∀ᵐ x, ‖deriv r x‖ ≤ 1 / M.tau := by
                  have : ∀ᵐ x : ℝ, x ∉ D := by
                    rw [ae_iff]; simpa using hDc.measure_zero volume
                  filter_upwards [this] with x hx using by simpa [Real.norm_eq_abs] using hbd x hx
                have hii : IntervalIntegrable (deriv r) volume a b := by
                  refine (intervalIntegrable_const (c := 1 / M.tau)).mono_fun
                    (measurable_deriv r).aestronglyMeasurable ?_
                  refine ae_restrict_of_ae ?_
                  filter_upwards [hae] with x hx
                  simpa [Real.norm_eq_abs, abs_of_pos htau] using hx
                have hftc := integral_eq_of_hasDerivAt_off_countable r (deriv r) hDc hc.continuousOn
                  (fun x hx => hder x hx.2) hii
                have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b)
                  (hae.mono fun x hx _ => hx)
                rw [hftc, Real.norm_eq_abs] at hb
                calc |r b - r a| ≤ 1 / M.tau * |b - a| := hb
                  _ = |b - a| / M.tau := by ring
              have hrcform : ∀ vL v, rcProgram M p vL (vL + M.tau * p) v =
                  max 0 (min p (p - (v - vL) / M.tau)) := by
                intro vL v
                have htp : 0 < M.tau * p := mul_pos htau hp0
                simp only [rcProgram]
                split_ifs with h1 h2
                · rw [min_eq_left, max_eq_right hp0.le]
                  have : (v - vL) / M.tau ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) htau.le
                  linarith
                · have h3 : 0 ≤ (v - vL) / M.tau := div_nonneg (by linarith) htau.le
                  have h4 : (v - vL) / M.tau < p := by rw [div_lt_iff₀ htau]; linarith
                  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
                · have h4 : p ≤ (v - vL) / M.tau := by rw [le_div_iff₀ htau]; linarith
                  rw [min_eq_right (by linarith), max_eq_left (by linarith)]
              -- single crossing: once a feasible reward exceeds the saturated one, it stays above it
              have hcross : ∀ r : ℝ → ℝ, (∀ v, r v ∈ Set.Icc 0 p) → IsRateConstrained M r →
                  ∀ vL v1 v, v1 ≤ v → rcProgram M p vL (vL + M.tau * p) v1 < r v1 →
                    rcProgram M p vL (vL + M.tau * p) v ≤ r v := by
                intro r hr hrc vL v1 v hv h1
                rw [hrcform] at h1 ⊢
                have hl := hlip r hrc v1 v
                rw [abs_of_nonneg (by linarith : 0 ≤ v - v1)] at hl
                have hl' : r v1 - (v - v1) / M.tau ≤ r v := by linarith [neg_abs_le (r v - r v1)]
                have hmin : p - (v1 - vL) / M.tau ≤ max 0 (min p (p - (v1 - vL) / M.tau)) := by
                  rcases min_choice p (p - (v1 - vL) / M.tau) with h | h
                  · rw [h] at h1; linarith [(hr v1).2, le_max_right 0 p]
                  · rw [h]; exact le_max_right _ _
                have e : p - (v1 - vL) / M.tau - (v - v1) / M.tau = p - (v - vL) / M.tau := by ring
                apply max_le (hr v).1
                exact (min_le_right _ _).trans (by linarith)
              have hv2 : M.σv2.toNNReal ≠ 0 := by
                have : 0 < M.σv2 := by unfold Model.σv2; positivity
                simpa using this
              have hzero : ∀ x (F : ℝ → ℝ), Continuous F → (∀ v, 0 ≤ F v) → Integrable F (M.posterior x) →
                  ∫ v, F v ∂(M.posterior x) = 0 → ∀ v, F v = 0 := by
                intro x F hFc hF0 hFi hFint
                have h1 := (integral_eq_zero_iff_of_nonneg (fun v => hF0 v) hFi).mp hFint
                have h2 : F =ᵐ[volume] 0 := (gaussianReal_absolutelyContinuous' _ hv2).ae_le h1
                have h3 := (hFc.ae_eq_iff_eq volume continuous_const).mp h2
                intro v; exact congrFun h3 v
              have hΦle1 : ∀ x, stdNormalCDF x ≤ 1 := by
                intro x
                have hint : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
                  have := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
                  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
                  simp only; ring_nf
                have h1 : ∫ z in Set.Iic x, Real.exp (-z ^ 2 / 2) ≤ ∫ z, Real.exp (-z ^ 2 / 2) :=
                  setIntegral_le_integral hint (Eventually.of_forall fun z => (Real.exp_pos _).le)
                have h2 : ∫ z, Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
                  have := integral_gaussian (1/2 : ℝ)
                  rw [show Real.pi / (1/2) = 2 * Real.pi by ring] at this
                  rw [← this]; congr 1; funext z; ring_nf
                unfold stdNormalCDF
                have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
                rw [h2] at h1
                calc 1 / Real.sqrt (2 * Real.pi) * ∫ z in Set.Iic x, Real.exp (-z ^ 2 / 2)
                    ≤ 1 / Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
                  _ = 1 := by field_simp
              have hΦcont : Continuous stdNormalCDF :=
                continuous_iff_continuousAt.mpr fun x => (hΦderiv x).continuousAt
              have hsVc : ∀ c, Continuous (M.salesVolume c) := fun c => by
                unfold Model.salesVolume; fun_prop
              have hexistVL : ∀ c, 0 < c → c < p →
                  ∃ vL, c + M.condReward (rcProgram M p vL (vL + M.tau * p)) c = p := by
                intro c hc0 hcp
                have : IsProbabilityMeasure (M.posterior c) := by unfold Model.posterior; infer_instance
                set F : ℝ → ℝ := fun vL => ∫ v, rcProgram M p vL (vL + M.tau * p) v ∂(M.posterior c) with hFdef
                have hjc : ∀ v, Continuous fun vL => rcProgram M p vL (vL + M.tau * p) v := fun v => by
                  simp_rw [hrcform]; fun_prop
                have hmeas : ∀ vL, AEStronglyMeasurable (rcProgram M p vL (vL + M.tau * p)) (M.posterior c) :=
                  fun vL => by
                    have : Continuous (rcProgram M p vL (vL + M.tau * p)) := by
                      rw [show rcProgram M p vL (vL + M.tau * p) = fun v => max 0 (min p (p - (v - vL) / M.tau))
                        from funext (hrcform vL)]; fun_prop
                    exact this.aestronglyMeasurable
                have hbd : ∀ vL, ∀ᵐ v ∂(M.posterior c), ‖rcProgram M p vL (vL + M.tau * p) v‖ ≤ p :=
                  fun vL => Eventually.of_forall fun v => by
                    rw [Real.norm_eq_abs, abs_of_nonneg ((hrcRC vL).1 v).1]; exact ((hrcRC vL).1 v).2
                have hFc : Continuous F :=
                  continuous_of_dominated hmeas hbd (integrable_const p) (Eventually.of_forall hjc)
                have htp : 0 < M.tau * p := mul_pos htau hp0
                have hTop : Tendsto F atTop (𝓝 (∫ _, p ∂(M.posterior c))) := by
                  refine tendsto_integral_filter_of_dominated_convergence (fun _ => p)
                    (Eventually.of_forall hmeas) (Eventually.of_forall hbd) (integrable_const p)
                    (Eventually.of_forall fun v => ?_)
                  refine tendsto_const_nhds.congr' ?_
                  filter_upwards [eventually_gt_atTop v] with vL hvL
                  simp [rcProgram, hvL]
                have hBot : Tendsto F atBot (𝓝 (∫ _, (0:ℝ) ∂(M.posterior c))) := by
                  refine tendsto_integral_filter_of_dominated_convergence (fun _ => p)
                    (Eventually.of_forall hmeas) (Eventually.of_forall hbd) (integrable_const p)
                    (Eventually.of_forall fun v => ?_)
                  refine tendsto_const_nhds.congr' ?_
                  filter_upwards [eventually_lt_atBot (v - M.tau * p)] with vL hvL
                  have h1 : ¬ v < vL := by intro h; linarith
                  have h2 : ¬ v < vL + M.tau * p := by intro h; linarith
                  simp [rcProgram, h1, h2]
                simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero] at hTop hBot
                obtain ⟨b, hb⟩ := (hTop.eventually (lt_mem_nhds (show p - c < p by linarith))).exists
                obtain ⟨a, ha⟩ := (hBot.eventually (gt_mem_nhds (show (0:ℝ) < p - c by linarith))).exists
                obtain ⟨vL, hvL⟩ := intermediate_value_univ a b hFc ⟨ha.le, hb.le⟩
                refine ⟨vL, ?_⟩
                unfold Model.condReward
                have : F vL = p - c := hvL
                simp only [hFdef] at this
                linarith
              have hpart : ∀ a : ℝ, Integrable (fun z => stdNormalPDF z * max (a - z) 0) ∧
                  ∫ z, stdNormalPDF z * max (a - z) 0 = a * stdNormalCDF a + stdNormalPDF a := by
                intro a
                have hint : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
                  have := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
                  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
                  simp only; ring_nf
                have hφint : Integrable stdNormalPDF := by
                  unfold stdNormalPDF; exact hint.const_mul _
                have hzφint : Integrable (fun z => z * stdNormalPDF z) := by
                  have := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul (1 / Real.sqrt (2 * Real.pi))
                  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
                  simp only [stdNormalPDF]; ring_nf
                have h1 : (fun z => stdNormalPDF z * max (a - z) 0) =
                    Set.indicator (Set.Iic a) (fun z => a * stdNormalPDF z - z * stdNormalPDF z) := by
                  funext z
                  by_cases hz : z ≤ a
                  · rw [Set.indicator_of_mem (by exact hz), max_eq_left (by linarith)]; ring
                  · rw [Set.indicator_of_notMem (by simpa using hz), max_eq_right (by linarith)]; ring
                refine ⟨h1 ▸ ((hφint.const_mul a).sub hzφint).indicator measurableSet_Iic, ?_⟩
                rw [h1, integral_indicator measurableSet_Iic,
                  integral_sub (hφint.const_mul a).integrableOn hzφint.integrableOn, integral_const_mul]
                have hΦ : ∫ z in Set.Iic a, stdNormalPDF z = stdNormalCDF a := by
                  unfold stdNormalPDF stdNormalCDF; rw [integral_const_mul]
                have hderiv : ∀ x, HasDerivAt (fun z => - stdNormalPDF z) (x * stdNormalPDF x) x := by
                  intro x
                  have h0 : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-x) x := by
                    have := (hasDerivAt_pow 2 x).const_mul (-1/2 : ℝ)
                    rw [show (fun z : ℝ => -z ^ 2 / 2) = fun y => -1 / 2 * y ^ 2 from by funext z; ring]
                    exact this.congr_deriv (by norm_num; ring)
                  have h1 := (h0.exp.const_mul (1 / Real.sqrt (2 * Real.pi))).neg
                  rw [show (fun z => -stdNormalPDF z) = -(fun y => 1 / Real.sqrt (2 * Real.pi) * Real.exp (-y ^ 2 / 2))
                    from by funext z; simp [stdNormalPDF]]
                  exact h1.congr_deriv (by simp only [stdNormalPDF]; ring)
                have hlim : Tendsto (fun z => - stdNormalPDF z) atBot (𝓝 0) := by
                  have hsq : Tendsto (fun z : ℝ => -z ^ 2 / 2) atBot atBot := by
                    have h0 : Tendsto (fun z : ℝ => (-z) ^ 2) atBot atTop :=
                      (tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop
                    have h0' : Tendsto (fun z : ℝ => z ^ 2 / 2) atBot atTop := by
                      refine (h0.atTop_div_const (by norm_num : (0:ℝ) < 2)).congr (fun z => ?_)
                      simp
                    exact (tendsto_neg_atTop_atBot.comp h0').congr (fun z => by simp [neg_div])
                  have := ((Real.tendsto_exp_atBot.comp hsq).const_mul (1 / Real.sqrt (2 * Real.pi))).neg
                  simpa [stdNormalPDF] using this
                have hz : ∫ z in Set.Iic a, z * stdNormalPDF z = - stdNormalPDF a := by
                  rw [integral_Iic_of_hasDerivAt_of_tendsto (f := fun z => - stdNormalPDF z)
                    (hderiv a).continuousAt.continuousWithinAt (fun x _ => hderiv x) hzφint.integrableOn hlim]
                  ring
                rw [hΦ, hz]; ring
              -- Indifference equation for the saturated linear reward, in closed form.
              have hweight : ∀ c : ℝ, ∃ K > 0, ∃ g : ℝ → ℝ, StrictMono g ∧ Continuous g ∧
                  (∀ h : ℝ → ℝ, Continuous h → (∀ v, |h v| ≤ p) →
                    Integrable (fun v => h v * g v) (M.posterior c) ∧
                    ∫ v, h v * M.salesVolume c v ∂M.prior = K * ∫ v, h v * g v ∂(M.posterior c)) ∧
                  (∀ v, g v = stdNormalCDF ((v - c) / M.σε) / stdNormalPDF ((v - c) / M.σε)) ∧
                  K ≤ (Real.sqrt (2 * Real.pi * M.σθ ^ 2))⁻¹ * (1 / Real.sqrt (2 * Real.pi)) /
                    (Real.sqrt (2 * Real.pi * M.σv2))⁻¹ := by
                intro c
                have hφpos : ∀ x, 0 < stdNormalPDF x := fun x => by unfold stdNormalPDF; positivity
                have hφc : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
                have hmills : ∀ a, 0 < a * stdNormalCDF a + stdNormalPDF a := by
                  intro a
                  rw [← (hpart a).2]
                  rw [integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (hφpos z).le (le_max_right _ _)) (hpart a).1]
                  have hsub : Set.Iio a ⊆ Function.support (fun z => stdNormalPDF z * max (a - z) 0) := by
                    intro z hz
                    simp only [Function.mem_support]
                    have hz' : z < a := hz
                    exact (mul_pos (hφpos z) (lt_max_of_lt_left (by linarith))).ne'
                  exact lt_of_lt_of_le (by simp) (measure_mono hsub)
                have hφd : ∀ x, HasDerivAt stdNormalPDF (-(x * stdNormalPDF x)) x := by
                  intro x
                  have h0 : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-x) x := by
                    have := (hasDerivAt_pow 2 x).const_mul (-1/2 : ℝ)
                    rw [show (fun z : ℝ => -z ^ 2 / 2) = fun y => -1 / 2 * y ^ 2 from by funext z; ring]
                    exact this.congr_deriv (by norm_num; ring)
                  have h1 := h0.exp.const_mul (1 / Real.sqrt (2 * Real.pi))
                  exact h1.congr_deriv (by simp only [stdNormalPDF]; ring)
                set R : ℝ → ℝ := fun a => stdNormalCDF a / stdNormalPDF a with hRdef
                have hRd : ∀ x, 0 < deriv R x := by
                  intro x
                  have := (hΦderiv x).div (hφd x) (hφpos x).ne'
                  rw [show R = stdNormalCDF / stdNormalPDF from rfl, this.deriv]
                  have e : (stdNormalPDF x * stdNormalPDF x - stdNormalCDF x * -(x * stdNormalPDF x)) /
                      stdNormalPDF x ^ 2 = (x * stdNormalCDF x + stdNormalPDF x) / stdNormalPDF x := by
                    field_simp; ring
                  rw [e]; exact div_pos (hmills x) (hφpos x)
                have hRm : StrictMono R := strictMono_of_deriv_pos hRd
                have hRc : Continuous R := hΦcont.div hφc (fun x => (hφpos x).ne')
                set g : ℝ → ℝ := fun v => R ((v - c) / M.σε) with hgdef
                have hgm : StrictMono g := fun a b hab => hRm (div_lt_div_of_pos_right (by linarith) hε)
                have hgc : Continuous g := hRc.comp (by fun_prop)
                have hθ2 : (M.σθ ^ 2).toNNReal ≠ 0 := by simp [hθ.ne']
                have hv0 : 0 < M.σv2 := by unfold Model.σv2; positivity
                set K : ℝ := (Real.sqrt (2 * Real.pi * M.σθ ^ 2))⁻¹ * (1 / Real.sqrt (2 * Real.pi)) *
                  Real.exp (-(c - M.θ) ^ 2 / (2 * (M.σε ^ 2 + M.σθ ^ 2))) / (Real.sqrt (2 * Real.pi * M.σv2))⁻¹
                  with hKdef
                have hK : 0 < K := by positivity
                have hid : ∀ v, gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v * stdNormalPDF ((v - c) / M.σε) =
                    K * gaussianPDFReal (M.postMean c) M.σv2.toNNReal v := by
                  intro v
                  rw [gaussianPDFReal_def, gaussianPDFReal_def]
                  simp only [Real.coe_toNNReal _ (sq_nonneg M.σθ), Real.coe_toNNReal _ hv0.le, stdNormalPDF, hKdef]
                  have hs : (Real.sqrt (2 * Real.pi * M.σv2))⁻¹ ≠ 0 := by positivity
                  have hexp : Real.exp (-(v - M.θ) ^ 2 / (2 * M.σθ ^ 2)) * Real.exp (-((v - c) / M.σε) ^ 2 / 2) =
                      Real.exp (-(c - M.θ) ^ 2 / (2 * (M.σε ^ 2 + M.σθ ^ 2))) *
                        Real.exp (-(v - M.postMean c) ^ 2 / (2 * M.σv2)) := by
                    rw [← Real.exp_add, ← Real.exp_add]
                    congr 1
                    unfold Model.postMean Model.tau Model.σv2
                    field_simp
                    ring
                  rw [show ∀ a b e1 e2 : ℝ, a * e1 * (b * e2) = a * b * (e1 * e2) from fun _ _ _ _ => by ring, hexp]
                  field_simp
                have hKle : K ≤ (Real.sqrt (2 * Real.pi * M.σθ ^ 2))⁻¹ * (1 / Real.sqrt (2 * Real.pi)) /
                    (Real.sqrt (2 * Real.pi * M.σv2))⁻¹ := by
                  have he : Real.exp (-(c - M.θ) ^ 2 / (2 * (M.σε ^ 2 + M.σθ ^ 2))) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (c - M.θ)])
                      (by positivity))
                  rw [hKdef]
                  have hA : 0 < (Real.sqrt (2 * Real.pi * M.σθ ^ 2))⁻¹ * (1 / Real.sqrt (2 * Real.pi)) := by positivity
                  have hD : 0 < (Real.sqrt (2 * Real.pi * M.σv2))⁻¹ := by positivity
                  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hA.le he) hD.le
                refine ⟨K, hK, g, hgm, hgc, fun h hh hb => ?_, fun v => rfl, hKle⟩
                have hpt : ∀ v, gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v * (h v * M.salesVolume c v) =
                    K * (gaussianPDFReal (M.postMean c) M.σv2.toNNReal v * (h v * g v)) := by
                  intro v
                  have e := hid v
                  simp only [Model.salesVolume, hgdef, hRdef]
                  have hne := (hφpos ((v - c) / M.σε)).ne'
                  field_simp
                  linear_combination (h v * stdNormalCDF ((v - c) / M.σε)) * e
                have hpI : Integrable (fun v => gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v * (h v * M.salesVolume c v)) := by
                  refine ((integrable_gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal).mul_const p).mono'
                    (by unfold Model.salesVolume; fun_prop) (Eventually.of_forall fun v => ?_)
                  have h1 := gaussianPDFReal_nonneg M.θ (M.σθ ^ 2).toNNReal v
                  have h2 : 0 ≤ M.salesVolume c v := (hΦpos _).le
                  have h3 : M.salesVolume c v ≤ 1 := hΦle1 _
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1, abs_mul, abs_of_nonneg h2]
                  have := hb v
                  have hp' : 0 ≤ p := (abs_nonneg _).trans this
                  exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (h v)]) h1
                constructor
                · unfold Model.posterior
                  rw [gaussianReal_of_var_ne_zero _ hv2, integrable_withDensity_iff_integrable_smul'
                    (by unfold gaussianPDF; fun_prop) (Eventually.of_forall fun x => by simp [gaussianPDF])]
                  have : Integrable (fun v => K⁻¹ * (gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v * (h v * M.salesVolume c v))) :=
                    hpI.const_mul _
                  refine this.congr (Eventually.of_forall fun v => ?_)
                  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, hpt]
                  field_simp
                · unfold Model.prior Model.posterior
                  rw [integral_gaussianReal_eq_integral_smul hθ2, integral_gaussianReal_eq_integral_smul hv2,
                    ← integral_const_mul]
                  congr 1; funext v
                  simp only [smul_eq_mul, hpt]
              -- Reduction: for a fixed cutoff, the saturated linear reward is the unique best reward.
              have hreduce : ∀ rhat c, FeasibleRC M p rhat c → 0 < c → c < p →
                  ∃ vL, FeasibleRC M p (rcProgram M p vL (vL + M.tau * p)) c ∧
                    M.expectedProfit p rhat c ≤ M.expectedProfit p (rcProgram M p vL (vL + M.tau * p)) c ∧
                    (M.expectedProfit p rhat c = M.expectedProfit p (rcProgram M p vL (vL + M.tau * p)) c →
                      ∀ v, rhat v = rcProgram M p vL (vL + M.tau * p) v) := by
                intro r c hF hc0 hcp
                obtain ⟨vL, hvL⟩ := hexistVL c hc0 hcp
                set f := rcProgram M p vL (vL + M.tau * p) with hfdef
                have hFf : FeasibleRC M p f c := ⟨(hrcRC vL).1, (hrcRC vL).2, hvL⟩
                refine ⟨vL, hFf, ?_⟩
                obtain ⟨K, hK, g, hgm, hgc, hw, -, -⟩ := hweight c
                have hrc : Continuous r := by obtain ⟨D, hD, -⟩ := hF.2.1; exact hD.1
                have hfc : Continuous f := by obtain ⟨D, hD, -⟩ := (hrcRC vL).2; exact hD.1
                set h := fun v => r v - f v with hhdef
                have hhc : Continuous h := hrc.sub hfc
                have hhb : ∀ v, |h v| ≤ p := fun v => abs_sub_le_iff.mpr
                  ⟨by linarith [(hF.1 v).2, (hFf.1 v).1], by linarith [(hF.1 v).1, (hFf.1 v).2]⟩
                have hbI : ∀ x (u : ℝ → ℝ), Continuous u → (∀ v, |u v| ≤ p) → Integrable u (M.posterior x) :=
                  fun x u hu hb => by
                    unfold Model.posterior
                    exact Integrable.of_bound hu.aestronglyMeasurable p
                      (Eventually.of_forall fun v => by simpa [Real.norm_eq_abs] using hb v)
                have habs : ∀ u : ℝ → ℝ, (∀ v, u v ∈ Set.Icc 0 p) → ∀ v, |u v| ≤ p := fun u hu v =>
                  abs_le.mpr ⟨by linarith [(hu v).1], (hu v).2⟩
                have hpost0 : ∫ v, h v ∂(M.posterior c) = 0 := by
                  have e1 := hF.2.2; have e2 := hFf.2.2
                  unfold Model.condReward at e1 e2
                  rw [integral_sub (hbI c r hrc (habs r hF.1)) (hbI c f hfc (habs f hFf.1))]; linarith
                have hprI : ∀ u : ℝ → ℝ, Continuous u → (∀ v, u v ∈ Set.Icc 0 p) →
                    Integrable (fun v => (p - u v) * M.salesVolume c v) M.prior := fun u hu hb => by
                  unfold Model.prior
                  refine Integrable.of_bound ((continuous_const.sub hu).mul (hsVc c)).aestronglyMeasurable p
                    (Eventually.of_forall fun v => ?_)
                  have h1 := hb v
                  have h2 : 0 ≤ M.salesVolume c v := (hΦpos _).le
                  have h3 : M.salesVolume c v ≤ 1 := hΦle1 _
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [h1.2]) h2)]
                  nlinarith [h1.1, h1.2]
                have hprof : M.expectedProfit p f c - M.expectedProfit p r c =
                    K * ∫ v, h v * g v ∂(M.posterior c) := by
                  rw [← (hw h hhc hhb).2]
                  unfold Model.expectedProfit
                  rw [← integral_sub (hprI f hfc hFf.1) (hprI r hrc hF.1)]
                  congr 1; funext v; simp only [hhdef]; ring
                have hkey : (∀ v, h v = 0) ∨ ∃ v0, ∀ v, 0 ≤ h v * (g v - g v0) := by
                  by_cases hS : ∃ s, f s < r s
                  · by_cases hB : BddBelow {s | f s < r s}
                    · right
                      refine ⟨sInf {s | f s < r s}, fun v => ?_⟩
                      rcases lt_trichotomy v (sInf {s | f s < r s}) with hv | hv | hv
                      · have hvS : ¬ f v < r v := fun hvS => absurd (csInf_le hB hvS) (not_le.mpr hv)
                        apply mul_nonneg_of_nonpos_of_nonpos
                        · simp only [hhdef]; linarith [not_lt.mp hvS]
                        · linarith [hgm hv]
                      · rw [hv]; simp
                      · obtain ⟨s, hs, hsv⟩ := exists_lt_of_csInf_lt hS hv
                        have := hcross r hF.1 hF.2.1 vL s v hsv.le hs
                        apply mul_nonneg
                        · simp only [hhdef]; linarith
                        · linarith [hgm hv]
                    · left
                      rw [not_bddBelow_iff] at hB
                      have hnn : ∀ v, 0 ≤ h v := fun v => by
                        obtain ⟨s, hs, hsv⟩ := hB v
                        have := hcross r hF.1 hF.2.1 vL s v hsv.le hs
                        simp only [hhdef]; linarith
                      exact hzero c h hhc hnn (hbI c h hhc hhb) hpost0
                  · left
                    push Not at hS
                    have hnn : ∀ v, 0 ≤ -h v := fun v => by simp only [hhdef]; linarith [hS v]
                    have := hzero c (fun v => -h v) hhc.neg hnn (hbI c h hhc hhb).neg
                      (by rw [integral_neg, hpost0, neg_zero])
                    intro v; linarith [this v]
                rcases hkey with h0 | ⟨v0, hv0⟩
                · have hz : ∫ v, h v * g v ∂(M.posterior c) = 0 := by
                    simp [h0]
                  rw [hz, mul_zero] at hprof
                  refine ⟨by linarith, fun _ v => ?_⟩
                  have := h0 v; simp only [hhdef] at this; linarith
                · have hI := (hw h hhc hhb).1
                  have hI2 : Integrable (fun v => h v * (g v - g v0)) (M.posterior c) := by
                    have := hI.sub ((hbI c h hhc hhb).mul_const (g v0))
                    refine this.congr (Eventually.of_forall fun v => ?_)
                    simp only [Pi.sub_apply]; ring
                  have hint2 : ∫ v, h v * (g v - g v0) ∂(M.posterior c) = ∫ v, h v * g v ∂(M.posterior c) := by
                    have e : (fun v => h v * (g v - g v0)) = fun v => h v * g v - h v * g v0 := by
                      funext v; ring
                    rw [e, integral_sub hI ((hbI c h hhc hhb).mul_const (g v0)), integral_mul_const, hpost0]
                    ring
                  have hnn : 0 ≤ ∫ v, h v * (g v - g v0) ∂(M.posterior c) := integral_nonneg hv0
                  refine ⟨by nlinarith, fun heq v => ?_⟩
                  have hz : ∫ v, h v * (g v - g v0) ∂(M.posterior c) = 0 := by
                    rw [hint2]
                    have : K * ∫ v, h v * g v ∂(M.posterior c) = 0 := by rw [← hprof]; linarith
                    rcases mul_eq_zero.mp this with h1 | h1
                    · exact absurd h1 hK.ne'
                    · exact h1
                  have hall := hzero c _ (hhc.mul (hgc.sub continuous_const)) hv0 hI2 hz
                  have hne : ∀ w, w ≠ v0 → h w = 0 := fun w hw => by
                    have := hall w
                    rcases mul_eq_zero.mp this with h1 | h1
                    · exact h1
                    · exact absurd (sub_eq_zero.mp h1) (hgm.injective.ne hw)
                  have hval : h v = 0 := by
                    by_cases hv : v = v0
                    · subst hv
                      have ht : Tendsto h (𝓝[≠] v) (𝓝 (h v)) := hhc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                      have ht0 : Tendsto h (𝓝[≠] v) (𝓝 0) := by
                        refine tendsto_const_nhds.congr' ?_
                        filter_upwards [self_mem_nhdsWithin] with w hw using (hne w hw).symm
                      exact tendsto_nhds_unique ht ht0
                    · exact hne v hv
                  simp only [hhdef] at hval; linarith
              -- Profitability: some saturated linear reward beats the no-reward case.
              have hprof1 : ∃ vL1 c1, FeasibleRC M p (rcProgram M p vL1 (vL1 + M.tau * p)) c1 ∧
                  M.expectedProfit p (fun _ => 0) p <
                    M.expectedProfit p (rcProgram M p vL1 (vL1 + M.tau * p)) c1 := by
                clear hlip hcross hzero hreduce hp
                have hφpos : ∀ x, 0 < stdNormalPDF x := fun x => by unfold stdNormalPDF; positivity
                have hφc : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
                have hpostP : ∀ x, IsProbabilityMeasure (M.posterior x) := fun x => by
                  unfold Model.posterior; infer_instance
                have hpriorP : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
                have hφle : ∀ x, stdNormalPDF x ≤ 1 / Real.sqrt (2 * Real.pi) := fun x => by
                  unfold stdNormalPDF
                  exact mul_le_of_le_one_right (by positivity)
                    (Real.exp_le_one_iff.mpr (by have := sq_nonneg x; linarith))
                have hmills : ∀ a, 0 < a * stdNormalCDF a + stdNormalPDF a := by
                  intro a
                  rw [← (hpart a).2]
                  rw [integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (hφpos z).le (le_max_right _ _)) (hpart a).1]
                  have hsub : Set.Iio a ⊆ Function.support (fun z => stdNormalPDF z * max (a - z) 0) := by
                    intro z hz
                    simp only [Function.mem_support]
                    have hz' : z < a := hz
                    exact (mul_pos (hφpos z) (lt_max_of_lt_left (by linarith))).ne'
                  exact lt_of_lt_of_le (by simp) (measure_mono hsub)
                have hmillsb : ∀ u, u < 0 → stdNormalCDF u / stdNormalPDF u < 1 / (-u) := by
                  intro u hu
                  have := hmills u
                  rw [div_lt_div_iff₀ (hφpos u) (by linarith only [hu])]
                  linarith only [this]
                have hΦmono : StrictMono stdNormalCDF :=
                  strictMono_of_deriv_pos (fun x => by rw [(hΦderiv x).deriv]; exact hφpos x)
                have hint : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
                  have := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
                  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
                  simp only; ring_nf
                have hφint : Integrable stdNormalPDF := by
                  unfold stdNormalPDF; exact hint.const_mul _
                have hΦI : ∀ a, ∫ z in Set.Iic a, stdNormalPDF z = stdNormalCDF a := by
                  intro a; unfold stdNormalPDF stdNormalCDF; rw [integral_const_mul]
                have hsvI : ∀ c, Integrable (M.salesVolume c) M.prior := fun c =>
                  Integrable.of_bound (hsVc c).aestronglyMeasurable 1 (Eventually.of_forall fun v => by
                    unfold Model.salesVolume
                    rw [Real.norm_eq_abs, abs_of_pos (hΦpos _)]; exact hΦle1 _)
                -- κ0 > 0
                set κ0 : ℝ := ∫ v, stdNormalPDF ((|v| + p) / M.σε) ∂M.prior with hκ0def
                have hκ0I : Integrable (fun v => stdNormalPDF ((|v| + p) / M.σε)) M.prior :=
                  Integrable.of_bound (by fun_prop : Continuous fun v => stdNormalPDF ((|v| + p) / M.σε)).aestronglyMeasurable
                    (1 / Real.sqrt (2 * Real.pi)) (Eventually.of_forall fun v => by
                      rw [Real.norm_eq_abs, abs_of_pos (hφpos _)]; exact hφle _)
                have hκ0 : 0 < κ0 := by
                  rw [hκ0def, integral_pos_iff_support_of_nonneg (fun v => (hφpos _).le) hκ0I]
                  have : Function.support (fun v => stdNormalPDF ((|v| + p) / M.σε)) = Set.univ :=
                    Set.eq_univ_of_forall fun v => (hφpos _).ne'
                  rw [this, measure_univ]; norm_num
                -- pointwise lower bound on Φ_c - Φ_p
                have hdiffb : ∀ c, 0 ≤ c → c < p → ∀ v, (p - c) / M.σε * stdNormalPDF ((|v| + p) / M.σε) ≤
                    stdNormalCDF ((v - c) / M.σε) - stdNormalCDF ((v - p) / M.σε) := by
                  intro c hc0 hcp v
                  have hab : (v - p) / M.σε < (v - c) / M.σε := div_lt_div_of_pos_right (by linarith) hε
                  obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope stdNormalCDF stdNormalPDF hab
                    hΦcont.continuousOn (fun x _ => hΦderiv x)
                  have hba : (v - c) / M.σε - (v - p) / M.σε = (p - c) / M.σε := by field_simp; ring
                  rw [hba] at hd
                  have hpos : 0 < (p - c) / M.σε := div_pos (by linarith) hε
                  have hd' : stdNormalCDF ((v - c) / M.σε) - stdNormalCDF ((v - p) / M.σε) =
                      (p - c) / M.σε * stdNormalPDF ξ := by
                    have := (eq_div_iff hpos.ne').mp hd; linarith
                  rw [hd']
                  apply mul_le_mul_of_nonneg_left _ hpos.le
                  have hA : -((|v| + p) / M.σε) ≤ (v - p) / M.σε := by
                    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [neg_abs_le v]) hε.le
                  have hB : (v - c) / M.σε ≤ (|v| + p) / M.σε :=
                    div_le_div_of_nonneg_right (by linarith only [le_abs_self v, hc0, hp0]) hε.le
                  have h1 := hξ.1; have h2 := hξ.2
                  unfold stdNormalPDF
                  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                  have : ξ ^ 2 ≤ ((|v| + p) / M.σε) ^ 2 :=
                    sq_le_sq' (by linarith only [hA, h1]) (by linarith only [hB, h2])
                  linarith only [this]
                -- constants
                set Kmax : ℝ := (Real.sqrt (2 * Real.pi * M.σθ ^ 2))⁻¹ * (1 / Real.sqrt (2 * Real.pi)) /
                    (Real.sqrt (2 * Real.pi * M.σv2))⁻¹ with hKmax
                have hv0 : 0 < M.σv2 := by unfold Model.σv2; positivity
                have hKm : 0 < Kmax := by positivity
                set κ : ℝ := p * κ0 / M.σε with hκdef
                have hκ : 0 < κ := by positivity
                set w : ℝ := -(Kmax / κ + 1) with hwdef
                have hw0 : w < 0 := by
                  have : 0 < Kmax / κ := by positivity
                  linarith
                have hKw : Kmax * (1 / (-w)) < κ := by
                  have e : κ * (Kmax / κ + 1) = Kmax + κ := by field_simp
                  rw [hwdef, neg_neg, mul_one_div, div_lt_iff₀ (by positivity), e]; linarith
                set T : ℝ := p / 2 + M.σε * w - M.tau * p - (M.tau * p + (1 - M.tau) * M.θ) with hT
                set z1 : ℝ := T / sigmaV M with hz1
                set δ : ℝ := min (p / 2) (p * stdNormalCDF z1 / 2) with hδdef
                have hδ0 : 0 < δ := lt_min (by linarith) (by have := hΦpos z1; positivity)
                have hδ1 : δ ≤ p / 2 := min_le_left _ _
                have hδ2 : δ < p * stdNormalCDF z1 := by
                  have := min_le_right (p / 2) (p * stdNormalCDF z1 / 2)
                  have := hΦpos z1
                  have : 0 < p * stdNormalCDF z1 := by positivity
                  linarith
                set c : ℝ := p - δ with hcdef
                have hc0 : 0 < c := by linarith
                have hcp : c < p := by linarith
                obtain ⟨vL, hvL⟩ := hexistVL c hc0 hcp
                set f := rcProgram M p vL (vL + M.tau * p) with hfdef
                have hFf : FeasibleRC M p f c := ⟨(hrcRC vL).1, (hrcRC vL).2, hvL⟩
                refine ⟨vL, c, hFf, ?_⟩
                have hfc : Continuous f := by
                  rw [show f = fun v => max 0 (min p (p - (v - vL) / M.tau)) from funext (hrcform vL)]; fun_prop
                have hfb : ∀ v, |f v| ≤ p := fun v => abs_le.mpr ⟨by linarith [(hFf.1 v).1, hp0], (hFf.1 v).2⟩
                have hfI : Integrable f (M.posterior c) :=
                  Integrable.of_bound hfc.aestronglyMeasurable p (Eventually.of_forall fun v => by
                    simpa [Real.norm_eq_abs] using hfb v)
                have hEf : ∫ v, f v ∂(M.posterior c) = p - c := by
                  have := hFf.2.2; unfold Model.condReward at this; linarith
                -- lower bound on the posterior mass below vL
                set m := M.postMean c with hm
                set s := sigmaV M with hs
                have hlow : p * stdNormalCDF ((vL - m) / s) ≤ p - c := by
                  have h := hFf.2.2
                  rw [hcondStd _ hfc.measurable] at h
                  have hI1 : Integrable (fun z => stdNormalPDF z * f (s * z + m)) := by
                    refine (hφint.mul_const p).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hφpos z)]
                    exact mul_le_mul_of_nonneg_left (hfb _) (hφpos z).le
                  have hI2 : Integrable (Set.indicator (Set.Iic ((vL - m) / s)) (fun z => p * stdNormalPDF z)) :=
                    (hφint.const_mul p).indicator measurableSet_Iic
                  have hle : ∫ z, Set.indicator (Set.Iic ((vL - m) / s)) (fun z => p * stdNormalPDF z) z ≤
                      ∫ z, stdNormalPDF z * f (s * z + m) := by
                    refine integral_mono hI2 hI1 fun z => ?_
                    by_cases hz : z ∈ Set.Iic ((vL - m) / s)
                    · rw [Set.indicator_of_mem hz]
                      have hz' : s * z + m ≤ vL := by
                        have := (le_div_iff₀ hsv).mp hz; linarith only [this]
                      have : f (s * z + m) = p := by
                        rw [hfdef, hrcform]
                        have : (s * z + m - vL) / M.tau ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hz']) htau.le
                        rw [min_eq_left (by linarith only [this]), max_eq_right hp0.le]
                      rw [this]; ring_nf; rfl
                    · rw [Set.indicator_of_notMem hz]
                      exact mul_nonneg (hφpos z).le (hFf.1 _).1
                  rw [integral_indicator measurableSet_Iic, integral_const_mul, hΦI] at hle
                  linarith only [hle, h]
                have hzL : (vL - m) / s < z1 := by
                  by_contra hcon
                  push Not at hcon
                  have := hΦmono.monotone hcon
                  have : p * stdNormalCDF z1 ≤ p * stdNormalCDF ((vL - m) / s) :=
                    mul_le_mul_of_nonneg_left this hp0.le
                  linarith
                have hvL1 : vL - m < T := by
                  have := (div_lt_iff₀ hsv).mp hzL
                  rw [hz1, div_mul_cancel₀ _ hsv.ne'] at this; exact this
                have hm1 : m ≤ M.tau * p + (1 - M.tau) * M.θ := by
                  rw [hm]; unfold Model.postMean
                  have := mul_le_mul_of_nonneg_left hcp.le htau.le; linarith
                set u : ℝ := (vL + M.tau * p - c) / M.σε with hu
                have hu0 : u < w := by
                  rw [hu, div_lt_iff₀ hε]
                  have : vL + M.tau * p < p / 2 + M.σε * w := by
                    rw [hT] at hvL1; linarith only [hvL1, hm1]
                  linarith only [this, hδ1, hcdef, mul_comm M.σε w]
                -- the weight function
                obtain ⟨K, hK, g, hgm, hgc, hw, hgdef, hKle⟩ := hweight c
                have hgH : g (vL + M.tau * p) < 1 / (-w) := by
                  rw [hgdef, ← hu]
                  refine (hmillsb u (by linarith only [hu0, hw0])).trans ?_
                  exact one_div_lt_one_div_of_lt (by linarith only [hw0]) (by linarith only [hu0])
                have hgH0 : 0 ≤ g (vL + M.tau * p) := by
                  rw [hgdef]; exact div_nonneg (hΦpos _).le (hφpos _).le
                have hW := hw f hfc hfb
                have hIg : ∫ v, f v * g v ∂(M.posterior c) ≤ g (vL + M.tau * p) * (p - c) := by
                  rw [← hEf, ← integral_const_mul]
                  refine integral_mono hW.1 (hfI.const_mul _) fun v => ?_
                  by_cases hv : v < vL + M.tau * p
                  · rw [mul_comm (g _)]
                    exact mul_le_mul_of_nonneg_left (hgm.monotone hv.le) (hFf.1 v).1
                  · have : f v = 0 := by
                      rw [hfdef]; unfold rcProgram
                      have : ¬ v < vL := by intro h; apply hv; linarith [mul_pos htau hp0]
                      simp [this, hv]
                    rw [this]; simp
                have hIg0 : 0 ≤ ∫ v, f v * g v ∂(M.posterior c) :=
                  integral_nonneg fun v => mul_nonneg (hFf.1 v).1 (by rw [hgdef]; exact div_nonneg (hΦpos _).le (hφpos _).le)
                -- profit decomposition
                have hprofit : M.expectedProfit p f c =
                    p * ∫ v, M.salesVolume c v ∂M.prior - K * ∫ v, f v * g v ∂(M.posterior c) := by
                  rw [← hW.2]
                  unfold Model.expectedProfit
                  have hfsI : Integrable (fun v => f v * M.salesVolume c v) M.prior :=
                    Integrable.of_bound (hfc.mul (hsVc c)).aestronglyMeasurable p (Eventually.of_forall fun v => by
                      unfold Model.salesVolume
                      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hΦpos _)]
                      have h1 := hΦle1 ((v - c) / M.σε)
                      have h2 := hΦpos ((v - c) / M.σε)
                      have h3 := hfb v
                      calc |f v| * stdNormalCDF ((v - c) / M.σε) ≤ p * 1 :=
                            mul_le_mul h3 h1 h2.le hp0.le
                        _ = p := mul_one p)
                  rw [← integral_const_mul, ← integral_sub ((hsvI c).const_mul p) hfsI]
                  congr 1; funext v; ring
                have hcorner0 : M.expectedProfit p (fun _ => 0) p = p * ∫ v, M.salesVolume p v ∂M.prior := by
                  unfold Model.expectedProfit
                  rw [← integral_const_mul]; congr 1; funext v; ring
                have hS : (p - c) / M.σε * κ0 ≤
                    ∫ v, M.salesVolume c v ∂M.prior - ∫ v, M.salesVolume p v ∂M.prior := by
                  rw [← integral_sub (hsvI c) (hsvI p), hκ0def, ← integral_const_mul]
                  exact integral_mono (hκ0I.const_mul _) ((hsvI c).sub (hsvI p))
                    fun v => hdiffb c hc0.le hcp v
                rw [hprofit, hcorner0]
                have h1 : K * ∫ v, f v * g v ∂(M.posterior c) ≤ Kmax * (g (vL + M.tau * p) * (p - c)) :=
                  (mul_le_mul_of_nonneg_right hKle hIg0).trans (mul_le_mul_of_nonneg_left hIg hKm.le)
                have h2 : Kmax * g (vL + M.tau * p) < κ :=
                  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hgH.le hKm.le) hKw
                have h3 : Kmax * g (vL + M.tau * p) * (p - c) < κ * (p - c) :=
                  mul_lt_mul_of_pos_right h2 (by linarith)
                have h4 : κ * (p - c) = p * ((p - c) / M.σε * κ0) := by rw [hκdef]; field_simp
                have h5 := mul_le_mul_of_nonneg_left hS hp0.le
                linarith only [h1, h3, h4, h5]
              -- Existence of an optimal cutoff in the saturated linear family.
              have hexist : ∃ vL c, FeasibleRC M p (rcProgram M p vL (vL + M.tau * p)) c ∧
                  ∀ vL' c', FeasibleRC M p (rcProgram M p vL' (vL' + M.tau * p)) c' →
                    M.expectedProfit p (rcProgram M p vL' (vL' + M.tau * p)) c' ≤
                      M.expectedProfit p (rcProgram M p vL (vL + M.tau * p)) c := by
                obtain ⟨vL1, c1, hF1, hgt⟩ := hprof1
                have hprior : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
                have hpost : ∀ c, IsProbabilityMeasure (M.posterior c) := fun c => by
                  unfold Model.posterior; infer_instance
                set fr : ℝ → ℝ → ℝ := fun vL v => max 0 (min p (p - (v - vL) / M.tau)) with hfr
                have hfeq : ∀ vL, rcProgram M p vL (vL + M.tau * p) = fr vL := fun vL => funext (hrcform vL)
                have hfr0 : ∀ vL v, 0 ≤ fr vL v ∧ fr vL v ≤ p := fun vL v =>
                  ⟨le_max_left _ _, max_le hp0.le (min_le_left _ _)⟩
                have hfrc : Continuous (fun q : ℝ × ℝ => fr q.1 q.2) := by simp only [hfr]; fun_prop
                have hfrc1 : ∀ vL, Continuous (fr vL) := fun vL => by simp only [hfr]; fun_prop
                have hfranti : ∀ vL a b, a ≤ b → fr vL b ≤ fr vL a := by
                  intro vL a b hab
                  simp only [hfr]
                  have : (a - vL) / M.tau ≤ (b - vL) / M.tau := div_le_div_of_nonneg_right (by linarith) htau.le
                  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
                have hmc : Continuous M.postMean := by
                  show Continuous fun x => M.tau * x + (1 - M.tau) * M.θ
                  fun_prop
                have hφint : Integrable stdNormalPDF := by
                  have := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
                    (1 / Real.sqrt (2 * Real.pi))
                  refine this.congr (Eventually.of_forall fun z => ?_)
                  simp only [stdNormalPDF]; ring_nf
                have hφnn : ∀ z, 0 ≤ stdNormalPDF z := fun z => by unfold stdNormalPDF; positivity
                have hφc : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
                have hφle : ∀ x, stdNormalPDF x ≤ 1 := by
                  intro x; unfold stdNormalPDF
                  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
                  have h2 : 1 ≤ Real.sqrt (2 * Real.pi) := by
                    have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
                    rwa [Real.sqrt_one] at this
                  have h3 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by rw [div_le_one (by linarith)]; exact h2
                  calc _ ≤ 1 * 1 := mul_le_mul h3 h1 (Real.exp_pos _).le zero_le_one
                    _ = 1 := by ring
                have hΦlip : ∀ a b, a ≤ b → stdNormalCDF b - stdNormalCDF a ≤ b - a := by
                  intro a b hab
                  have := image_sub_le_mul_sub_of_deriv_le (fun x => (hΦderiv x).differentiableAt) (C := 1)
                    (fun x => by rw [(hΦderiv x).deriv]; exact hφle x) hab
                  linarith
                set Pi : ℝ × ℝ → ℝ := fun x => ∫ v, (p - fr x.1 v) * stdNormalCDF ((v - x.2) / M.σε) ∂M.prior
                  with hPidef
                set Gx : ℝ × ℝ → ℝ := fun x => x.2 + ∫ z, stdNormalPDF z * fr x.1 (sigmaV M * z + M.postMean x.2)
                  with hGxdef
                have hPie : ∀ vL c, M.expectedProfit p (rcProgram M p vL (vL + M.tau * p)) c = Pi (vL, c) := by
                  intro vL c; unfold Model.expectedProfit Model.salesVolume; rw [hfeq]
                have hGe : ∀ vL c, c + M.condReward (rcProgram M p vL (vL + M.tau * p)) c = Gx (vL, c) := by
                  intro vL c; rw [hfeq, hcondStd _ (hfrc1 vL).measurable]
                have hPiI : ∀ vL c, Integrable (fun v => (p - fr vL v) * stdNormalCDF ((v - c) / M.σε)) M.prior :=
                  fun vL c => by
                    refine Integrable.of_bound ((continuous_const.sub (hfrc1 vL)).mul
                      (hΦcont.comp (by fun_prop))).aestronglyMeasurable p (Eventually.of_forall fun v => ?_)
                    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [(hfr0 vL v).2]) (hΦpos _).le)]
                    nlinarith [(hfr0 vL v).1, (hfr0 vL v).2, hΦle1 ((v - c) / M.σε), hΦpos ((v - c) / M.σε)]
                have hPic : Continuous Pi := by
                  simp only [hPidef]
                  refine continuous_of_dominated (bound := fun _ => p) (fun x => ?_)
                    (fun x => Eventually.of_forall fun v => ?_) (integrable_const p) (Eventually.of_forall fun v => ?_)
                  · exact ((continuous_const.sub (hfrc1 x.1)).mul (hΦcont.comp (by fun_prop))).aestronglyMeasurable
                  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [(hfr0 x.1 v).2]) (hΦpos _).le)]
                    nlinarith [(hfr0 x.1 v).1, (hfr0 x.1 v).2, hΦle1 ((v - x.2) / M.σε), hΦpos ((v - x.2) / M.σε)]
                  · exact (continuous_const.sub (hfrc.comp (continuous_fst.prodMk continuous_const))).mul
                      (hΦcont.comp (by fun_prop))
                have hGc : Continuous Gx := by
                  simp only [hGxdef]
                  refine continuous_snd.add (continuous_of_dominated (bound := fun z => p * stdNormalPDF z)
                    (fun x => ?_) (fun x => Eventually.of_forall fun z => ?_) (hφint.const_mul p)
                    (Eventually.of_forall fun z => ?_))
                  · exact (hφc.mul ((hfrc1 x.1).comp (by fun_prop))).aestronglyMeasurable
                  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφnn z) (hfr0 _ _).1), mul_comm p]
                    exact mul_le_mul_of_nonneg_left (hfr0 _ _).2 (hφnn z)
                  · exact continuous_const.mul (hfrc.comp (continuous_fst.prodMk
                      (continuous_const.add (hmc.comp continuous_snd))))
                have hcR : ∀ vL c, 0 ≤ M.condReward (rcProgram M p vL (vL + M.tau * p)) c ∧
                    M.condReward (rcProgram M p vL (vL + M.tau * p)) c ≤ p := by
                  intro vL c
                  have := hpost c
                  unfold Model.condReward; rw [hfeq]
                  have hI : Integrable (fr vL) (M.posterior c) :=
                    Integrable.of_bound (hfrc1 vL).aestronglyMeasurable p (Eventually.of_forall fun v => by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hfr0 vL v).1]; exact (hfr0 vL v).2)
                  constructor
                  · exact integral_nonneg fun v => (hfr0 vL v).1
                  · calc ∫ v, fr vL v ∂M.posterior c ≤ ∫ v, p ∂M.posterior c :=
                          integral_mono hI (integrable_const p) fun v => (hfr0 vL v).2
                      _ = p := by simp
                have hcIcc : ∀ x : ℝ × ℝ, Gx x = p → 0 ≤ x.2 ∧ x.2 ≤ p := by
                  intro x hx
                  have e := hGe x.1 x.2
                  have h := hcR x.1 x.2
                  rw [hx] at e
                  constructor <;> linarith [h.1, h.2]
                -- upper tail: large vL gives small profit
                have hU' : Tendsto (fun vL => ∫ v, (p - fr vL v) ∂M.prior) atTop (𝓝 (∫ v, (0:ℝ) ∂M.prior)) := by
                  refine tendsto_integral_filter_of_dominated_convergence (fun _ => p)
                    (Eventually.of_forall fun vL => (continuous_const.sub (hfrc1 vL)).aestronglyMeasurable)
                    (Eventually.of_forall fun vL => Eventually.of_forall fun v => ?_) (integrable_const p)
                    (Eventually.of_forall fun v => ?_)
                  · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hfr0 vL v).2])]; linarith [(hfr0 vL v).1]
                  · refine tendsto_const_nhds.congr' ?_
                    filter_upwards [eventually_gt_atTop v] with vL hvL
                    have : (v - vL) / M.tau ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) htau.le
                    simp only [hfr]; rw [min_eq_left (by linarith), max_eq_right hp0.le]; ring
                simp only [integral_zero] at hU'
                set D : ℝ → ℝ := fun vL => ∫ z, stdNormalPDF z * fr vL (sigmaV M * z + (1 - M.tau) * M.θ) with hDdef
                have hD' : Tendsto D atBot (𝓝 (∫ _z : ℝ, (0:ℝ))) := by
                  refine tendsto_integral_filter_of_dominated_convergence (fun z => p * stdNormalPDF z)
                    (Eventually.of_forall fun vL => (hφc.mul ((hfrc1 vL).comp (by fun_prop))).aestronglyMeasurable)
                    (Eventually.of_forall fun vL => Eventually.of_forall fun z => ?_) (hφint.const_mul p)
                    (Eventually.of_forall fun z => ?_)
                  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφnn z) (hfr0 _ _).1), mul_comm p]
                    exact mul_le_mul_of_nonneg_left (hfr0 _ _).2 (hφnn z)
                  · refine tendsto_const_nhds.congr' ?_
                    filter_upwards [eventually_lt_atBot (sigmaV M * z + (1 - M.tau) * M.θ - M.tau * p)] with vL hvL
                    have : p ≤ (sigmaV M * z + (1 - M.tau) * M.θ - vL) / M.tau := by
                      rw [le_div_iff₀ htau]; linarith
                    simp only [hfr]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
                simp only [integral_zero] at hD'
                set corner := M.expectedProfit p (fun _ => 0) p with hcornerdef
                have hcorner_eq : corner = ∫ v, p * stdNormalCDF ((v - p) / M.σε) ∂M.prior := by
                  simp only [hcornerdef, Model.expectedProfit, Model.salesVolume, sub_zero]
                have hcorner0 : 0 ≤ corner := by
                  rw [hcorner_eq]; exact integral_nonneg fun v => mul_nonneg hp0.le (hΦpos _).le
                set s1 := Pi (vL1, c1) with hs1def
                have hs1 : corner < s1 := by rw [hs1def, ← hPie]; exact hgt
                have hs1pos : 0 < s1 := lt_of_le_of_lt hcorner0 hs1
                obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (hU'.eventually (gt_mem_nhds hs1pos))
                have hεp : 0 < (s1 - corner) * M.σε / p := div_pos (mul_pos (by linarith) hε) hp0
                obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp (hD'.eventually (gt_mem_nhds hεp))
                have hupper : ∀ x : ℝ × ℝ, Pi x ≤ ∫ v, (p - fr x.1 v) ∂M.prior := by
                  intro x
                  refine integral_mono (hPiI x.1 x.2) ((integrable_const p).sub
                    (Integrable.of_bound (hfrc1 x.1).aestronglyMeasurable p (Eventually.of_forall fun v => by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hfr0 x.1 v).1]; exact (hfr0 x.1 v).2))) fun v => ?_
                  have h1 := hfr0 x.1 v
                  have h2 := hΦle1 ((v - x.2) / M.σε)
                  have h3 := hΦpos ((v - x.2) / M.σε)
                  show (p - fr x.1 v) * stdNormalCDF ((v - x.2) / M.σε) ≤ p - fr x.1 v
                  nlinarith
                have hlower : ∀ x : ℝ × ℝ, Gx x = p → Pi x ≤ corner + p * D x.1 / M.σε := by
                  intro x hx
                  obtain ⟨hc0, hcp⟩ := hcIcc x hx
                  have hδ : p - x.2 ≤ D x.1 := by
                    have e : p - x.2 = ∫ z, stdNormalPDF z * fr x.1 (sigmaV M * z + M.postMean x.2) := by
                      have : Gx x = x.2 + ∫ z, stdNormalPDF z * fr x.1 (sigmaV M * z + M.postMean x.2) := rfl
                      linarith
                    rw [e]
                    refine integral_mono ((hφint.const_mul p).mono'
                        (hφc.mul ((hfrc1 x.1).comp (by fun_prop))).aestronglyMeasurable
                        (Eventually.of_forall fun z => ?_))
                      ((hφint.const_mul p).mono' (hφc.mul ((hfrc1 x.1).comp (by fun_prop))).aestronglyMeasurable
                        (Eventually.of_forall fun z => ?_)) fun z => ?_
                    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφnn z) (hfr0 _ _).1), mul_comm p]
                      exact mul_le_mul_of_nonneg_left (hfr0 _ _).2 (hφnn z)
                    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφnn z) (hfr0 _ _).1), mul_comm p]
                      exact mul_le_mul_of_nonneg_left (hfr0 _ _).2 (hφnn z)
                    · refine mul_le_mul_of_nonneg_left (hfranti _ _ _ ?_) (hφnn z)
                      show sigmaV M * z + (1 - M.tau) * M.θ ≤ sigmaV M * z + (M.tau * x.2 + (1 - M.tau) * M.θ)
                      nlinarith [mul_nonneg htau.le hc0]
                  have hI1 : Integrable (fun v => p * stdNormalCDF ((v - p) / M.σε)) M.prior :=
                    Integrable.of_bound ((continuous_const.mul (hΦcont.comp (by fun_prop))).aestronglyMeasurable) p
                      (Eventually.of_forall fun v => by
                        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0.le (hΦpos _).le)]
                        nlinarith [hΦle1 ((v - p) / M.σε)])
                  have hstep : Pi x ≤ ∫ v, (p * stdNormalCDF ((v - p) / M.σε) + p * ((p - x.2) / M.σε)) ∂M.prior := by
                    refine integral_mono (hPiI x.1 x.2) (hI1.add (integrable_const _)) fun v => ?_
                    have hl := hΦlip ((v - p) / M.σε) ((v - x.2) / M.σε)
                      (div_le_div_of_nonneg_right (by linarith) hε.le)
                    have e : (v - x.2) / M.σε - (v - p) / M.σε = (p - x.2) / M.σε := by ring
                    have h1 := hfr0 x.1 v
                    have h3 := hΦpos ((v - x.2) / M.σε)
                    show (p - fr x.1 v) * stdNormalCDF ((v - x.2) / M.σε) ≤
                      p * stdNormalCDF ((v - p) / M.σε) + p * ((p - x.2) / M.σε)
                    have h4 : p * stdNormalCDF ((v - x.2) / M.σε) ≤
                        p * (stdNormalCDF ((v - p) / M.σε) + (p - x.2) / M.σε) :=
                      mul_le_mul_of_nonneg_left (by linarith) hp0.le
                    nlinarith [mul_nonneg h1.1 h3.le]
                  rw [integral_add hI1 (integrable_const _), integral_const, probReal_univ, one_smul,
                    ← hcorner_eq] at hstep
                  have : p * ((p - x.2) / M.σε) ≤ p * D x.1 / M.σε := by
                    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδ hε.le) hp0.le
                  linarith
                have hsmall : ∀ x : ℝ × ℝ, Gx x = p → (x.1 ≤ a ∨ b ≤ x.1) → Pi x < s1 := by
                  intro x hx h
                  rcases h with h | h
                  · have h1 := ha x.1 h
                    have h2 := hlower x hx
                    have h3 : p * D x.1 / M.σε < s1 - corner := by
                      rw [div_lt_iff₀ hε]; rw [lt_div_iff₀ hp0] at h1; linarith
                    linarith
                  · exact lt_of_le_of_lt (hupper x) (hb x.1 h)
                set T : Set (ℝ × ℝ) := {x | Gx x = p ∧ s1 ≤ Pi x} with hTdef
                have hTc : IsClosed T := (isClosed_eq hGc continuous_const).inter (isClosed_le continuous_const hPic)
                have hTsub : T ⊆ Set.Icc a b ×ˢ Set.Icc 0 p := by
                  intro x hx
                  have hc := hcIcc x hx.1
                  refine ⟨⟨?_, ?_⟩, hc.1, hc.2⟩
                  · by_contra h; push Not at h; exact absurd hx.2 (not_le.mpr (hsmall x hx.1 (Or.inl h.le)))
                  · by_contra h; push Not at h; exact absurd hx.2 (not_le.mpr (hsmall x hx.1 (Or.inr h.le)))
                have hTk : IsCompact T := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hTc hTsub
                have hmem1 : (vL1, c1) ∈ T := ⟨by rw [← hGe]; exact hF1.2.2, le_rfl⟩
                obtain ⟨x0, hx0T, hx0max⟩ := hTk.exists_isMaxOn ⟨_, hmem1⟩ hPic.continuousOn
                have hfeas : ∀ vL c, Gx (vL, c) = p → FeasibleRC M p (rcProgram M p vL (vL + M.tau * p)) c :=
                  fun vL c h => ⟨(hrcRC vL).1, (hrcRC vL).2, by rw [hGe]; exact h⟩
                refine ⟨x0.1, x0.2, hfeas _ _ hx0T.1, fun vL' c' hf' => ?_⟩
                rw [hPie, hPie]
                have hG' : Gx (vL', c') = p := by rw [← hGe]; exact hf'.2.2
                by_cases h : s1 ≤ Pi (vL', c')
                · exact isMaxOn_iff.mp hx0max _ ⟨hG', h⟩
                · exact (lt_of_not_ge h).le.trans hx0T.2
              have hindiff : ∀ vL c, FeasibleRC M p (rcProgram M p vL (vL + M.tau * p)) c →
                  p = c + sigmaV M / M.tau *
                      ((vL + M.tau * p - M.postMean c) / sigmaV M * stdNormalCDF ((vL + M.tau * p - M.postMean c) / sigmaV M) -
                        (vL - M.postMean c) / sigmaV M * stdNormalCDF ((vL - M.postMean c) / sigmaV M) +
                        stdNormalPDF ((vL + M.tau * p - M.postMean c) / sigmaV M) -
                        stdNormalPDF ((vL - M.postMean c) / sigmaV M)) := by
                intro vL c hF
                obtain ⟨D, hD, -⟩ := hF.2.1
                have h := hF.2.2
                rw [hcondStd _ hD.1.measurable] at h
                set m := M.postMean c with hm
                set s := sigmaV M with hs
                have hpt : ∀ z, stdNormalPDF z * rcProgram M p vL (vL + M.tau * p) (s * z + m) =
                    s / M.tau * (stdNormalPDF z * max ((vL + M.tau * p - m) / s - z) 0 -
                      stdNormalPDF z * max ((vL - m) / s - z) 0) := by
                  intro z
                  have e1 : (vL + M.tau * p - m) / s - z = (vL + M.tau * p - (s * z + m)) / s := by
                    field_simp; ring
                  have e2 : (vL - m) / s - z = (vL - (s * z + m)) / s := by
                    field_simp; ring
                  rw [e1, e2]
                  have hp : 0 ≤ p := (hF.1 0).1.trans (hF.1 0).2
                  have htp : 0 ≤ M.tau * p := mul_nonneg htau.le hp
                  set u := s * z + m
                  unfold rcProgram
                  split_ifs with h1 h2
                  · rw [max_eq_left (div_nonneg (by linarith) hsv.le), max_eq_left (div_nonneg (by linarith) hsv.le)]
                    field_simp; ring
                  · rw [max_eq_left (div_nonneg (by linarith) hsv.le),
                      max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hsv.le)]
                    field_simp; ring
                  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hsv.le),
                      max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hsv.le)]
                    ring
                simp_rw [hpt] at h
                rw [integral_const_mul, integral_sub (hpart _).1 (hpart _).1, (hpart _).2, (hpart _).2] at h
                linarith
              -- First-order condition at an optimum.
              have hfoc : ∀ vL c, IsOptimalRC M p (rcProgram M p vL (vL + M.tau * p)) c →
                  (∫ w in vL..(vL + M.tau * p), stdNormalCDF ((w - c) / M.σε) * (stdNormalPDF ((M.θ - w) / M.σθ) / M.σθ)) /
                        (stdNormalCDF ((vL + M.tau * p - M.postMean c) / sigmaV M) -
                          stdNormalCDF ((vL - M.postMean c) / sigmaV M)) =
                      c * M.psi c / (1 + stdNormalCDF ((vL - M.postMean c) / sigmaV M) -
                          stdNormalCDF ((vL + M.tau * p - M.postMean c) / sigmaV M)) := by
                intro vL c hopt
                have hF := hopt.1
                set s := sigmaV M with hs
                set θ' := (1 - M.tau) * M.θ with hθ'
                have hφpos : ∀ x, 0 < stdNormalPDF x := fun x => by unfold stdNormalPDF; positivity
                have hφc : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
                have hφd : ∀ x, HasDerivAt stdNormalPDF (-(x * stdNormalPDF x)) x := by
                  intro x
                  have h0 : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-x) x := by
                    have := (hasDerivAt_pow 2 x).const_mul (-1/2 : ℝ)
                    rw [show (fun z : ℝ => -z ^ 2 / 2) = fun y => -1 / 2 * y ^ 2 from by funext z; ring]
                    exact this.congr_deriv (by norm_num; ring)
                  have h1 := h0.exp.const_mul (1 / Real.sqrt (2 * Real.pi))
                  exact h1.congr_deriv (by simp only [stdNormalPDF]; ring)
                have hφle : ∀ x, stdNormalPDF x ≤ 1 := by
                  intro x; unfold stdNormalPDF
                  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
                  have h2 : 1 ≤ Real.sqrt (2 * Real.pi) := by
                    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
                  have h3 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by rw [div_le_one (by linarith)]; exact h2
                  calc _ ≤ 1 * 1 := mul_le_mul h3 h1 (Real.exp_pos _).le zero_le_one
                    _ = 1 := by ring
                have hΦlip : ∀ a b, |stdNormalCDF a - stdNormalCDF b| ≤ |a - b| := by
                  have key : ∀ a b, a ≤ b → stdNormalCDF b - stdNormalCDF a ≤ b - a := by
                    intro a b hab
                    have := image_sub_le_mul_sub_of_deriv_le (fun x => (hΦderiv x).differentiableAt) (C := 1)
                      (fun x => by rw [(hΦderiv x).deriv]; exact hφle x) hab
                    linarith
                  have hmono : StrictMono stdNormalCDF :=
                    strictMono_of_deriv_pos (fun x => by rw [(hΦderiv x).deriv]; exact hφpos x)
                  intro a b
                  rcases le_total a b with hab | hab
                  · rw [abs_of_nonpos (by linarith [hmono.monotone hab]), abs_of_nonpos (by linarith)]
                    linarith [key a b hab]
                  · rw [abs_of_nonneg (by linarith [hmono.monotone hab]), abs_of_nonneg (by linarith)]
                    linarith [key b a hab]
                have hΦmono : StrictMono stdNormalCDF :=
                  strictMono_of_deriv_pos (fun x => by rw [(hΦderiv x).deriv]; exact hφpos x)
                -- the antiderivative A of Φ
                set A : ℝ → ℝ := fun a => a * stdNormalCDF a + stdNormalPDF a with hAdef
                have hAd : ∀ a, HasDerivAt A (stdNormalCDF a) a := by
                  intro a
                  have := ((hasDerivAt_id' a).mul (hΦderiv a)).add (hφd a)
                  exact this.congr_deriv (by ring)
                set h : ℝ → ℝ := fun u => s / M.tau * (A ((u + M.tau * p - θ') / s) - A ((u - θ') / s))
                  with hhdef
                have hG : ∀ vL c, M.condReward (rcProgram M p vL (vL + M.tau * p)) c = h (vL - M.tau * c) := by
                  intro vL c
                  obtain ⟨D, hD, -⟩ := (hrcRC vL).2
                  rw [hcondStd _ hD.1.measurable]
                  set m := M.postMean c with hm
                  have hpt : ∀ z, stdNormalPDF z * rcProgram M p vL (vL + M.tau * p) (s * z + m) =
                      s / M.tau * (stdNormalPDF z * max ((vL + M.tau * p - m) / s - z) 0 -
                        stdNormalPDF z * max ((vL - m) / s - z) 0) := by
                    intro z
                    have e1 : (vL + M.tau * p - m) / s - z = (vL + M.tau * p - (s * z + m)) / s := by
                      field_simp; ring
                    have e2 : (vL - m) / s - z = (vL - (s * z + m)) / s := by
                      field_simp; ring
                    rw [e1, e2]
                    have htp : 0 ≤ M.tau * p := mul_nonneg htau.le hp0.le
                    set u := s * z + m
                    unfold rcProgram
                    split_ifs with h1 h2
                    · rw [max_eq_left (div_nonneg (by linarith) hsv.le), max_eq_left (div_nonneg (by linarith) hsv.le)]
                      field_simp; ring
                    · rw [max_eq_left (div_nonneg (by linarith) hsv.le),
                        max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hsv.le)]
                      field_simp; ring
                    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hsv.le),
                        max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hsv.le)]
                      ring
                  simp_rw [hpt]
                  rw [integral_const_mul, integral_sub (hpart _).1 (hpart _).1, (hpart _).2, (hpart _).2]
                  have e1 : vL + M.tau * p - m = vL - M.tau * c + M.tau * p - θ' := by
                    rw [hm, hθ']; unfold Model.postMean; ring
                  have e2 : vL - m = vL - M.tau * c - θ' := by
                    rw [hm, hθ']; unfold Model.postMean; ring
                  rw [e1, e2]

                have hhd : ∀ u, HasDerivAt h ((stdNormalCDF ((u + M.tau * p - θ') / s) -
                    stdNormalCDF ((u - θ') / s)) / M.tau) u := by
                  intro u
                  have h1 : HasDerivAt (fun u => (u + M.tau * p - θ') / s) (1 / s) u :=
                    (((hasDerivAt_id' u).add_const (M.tau * p)).sub_const θ').div_const s
                  have h2 : HasDerivAt (fun u => (u - θ') / s) (1 / s) u :=
                    ((hasDerivAt_id' u).sub_const θ').div_const s
                  have := (((hAd _).comp u h1).sub ((hAd _).comp u h2)).const_mul (s / M.tau)
                  exact this.congr_deriv (by field_simp)
                have hΔpos : ∀ u, 0 < stdNormalCDF ((u + M.tau * p - θ') / s) - stdNormalCDF ((u - θ') / s) := by
                  intro u
                  have : (u - θ') / s < (u + M.tau * p - θ') / s :=
                    div_lt_div_of_pos_right (by linarith [mul_pos htau hp0]) hsv
                  linarith [hΦmono this]
                have hhle : ∀ a b, a ≤ b → h b - h a ≤ (b - a) / M.tau := by
                  intro a b hab
                  have := image_sub_le_mul_sub_of_deriv_le (fun x => (hhd x).differentiableAt) (C := 1 / M.tau)
                    (fun x => by
                      rw [(hhd x).deriv]
                      apply div_le_div_of_nonneg_right _ htau.le
                      linarith [hΦle1 ((x + M.tau * p - θ') / s), hΦpos ((x - θ') / s)]) hab
                  linarith [show 1 / M.tau * (b - a) = (b - a) / M.tau by ring]
                have hhmono : Monotone h :=
                  (strictMono_of_deriv_pos (fun x => by rw [(hhd x).deriv]; exact div_pos (hΔpos x) htau)).monotone
                have hhabs : ∀ a b, |h a - h b| ≤ |a - b| / M.tau := by
                  intro a b
                  rcases le_total a b with hab | hab
                  · rw [abs_of_nonpos (by linarith [hhmono hab]), abs_of_nonpos (by linarith)]
                    have := hhle a b hab
                    rw [div_eq_mul_inv] at this ⊢; linarith
                  · rw [abs_of_nonneg (by linarith [hhmono hab]), abs_of_nonneg (by linarith)]
                    exact hhle b a hab
                -- the constraint curve
                set vLf : ℝ → ℝ := fun u => u + M.tau * (p - h u) with hvLf
                set cf : ℝ → ℝ := fun u => p - h u with hcf
                set u0 := vL - M.tau * c with hu0
                have hfeas_c : c + h u0 = p := by rw [← hG]; exact hF.2.2
                have hvL0 : vLf u0 = vL := by
                  show u0 + M.tau * (p - h u0) = vL
                  rw [show p - h u0 = c by linarith, hu0]; ring
                have hc0 : cf u0 = c := by show p - h u0 = c; linarith
                have hcurve : ∀ u, FeasibleRC M p (rcProgram M p (vLf u) (vLf u + M.tau * p)) (cf u) := by
                  intro u
                  refine ⟨(hrcRC _).1, (hrcRC _).2, ?_⟩
                  rw [hG]
                  have : vLf u - M.tau * cf u = u := by simp only [hvLf, hcf]; ring
                  rw [this]; simp only [hcf]; ring
                set fr : ℝ → ℝ → ℝ := fun a v => max 0 (min p (p - (v - a) / M.tau)) with hfr
                set F : ℝ → ℝ → ℝ := fun u v => (p - fr (vLf u) v) * stdNormalCDF ((v - cf u) / M.σε) with hFdef
                have hgF : ∀ u, M.expectedProfit p (rcProgram M p (vLf u) (vLf u + M.tau * p)) (cf u) =
                    ∫ v, F u v ∂M.prior := by
                  intro u; unfold Model.expectedProfit Model.salesVolume; simp only [hrcform]; rfl
                have hmax : IsLocalMax (fun u => ∫ v, F u v ∂M.prior) u0 := by
                  refine Filter.Eventually.of_forall fun u => ?_
                  show ∫ v, F u v ∂M.prior ≤ ∫ v, F u0 v ∂M.prior
                  rw [← hgF, ← hgF, hvL0, hc0]
                  exact hopt.2 _ _ (hcurve u)
                set Δ0 := stdNormalCDF ((vL + M.tau * p - M.postMean c) / s) -
                  stdNormalCDF ((vL - M.postMean c) / s) with hΔ0
                have hhd0 : HasDerivAt h (Δ0 / M.tau) u0 := by
                  have e1 : (u0 + M.tau * p - θ') / s = (vL + M.tau * p - M.postMean c) / s := by
                    rw [hu0, hθ']; unfold Model.postMean; ring
                  have e2 : (u0 - θ') / s = (vL - M.postMean c) / s := by
                    rw [hu0, hθ']; unfold Model.postMean; ring
                  have := hhd u0
                  rw [e1, e2] at this
                  exact this
                have hΔ0pos : 0 < Δ0 := by
                  have := hΔpos u0
                  have e1 : (u0 + M.tau * p - θ') / s = (vL + M.tau * p - M.postMean c) / s := by
                    rw [hu0, hθ']; unfold Model.postMean; ring
                  have e2 : (u0 - θ') / s = (vL - M.postMean c) / s := by
                    rw [hu0, hθ']; unfold Model.postMean; ring
                  rw [e1, e2] at this; exact this
                have hΔ0lt : Δ0 < 1 := by
                  linarith [hΦle1 ((vL + M.tau * p - M.postMean c) / s), hΦpos ((vL - M.postMean c) / s)]
                have hvLd : HasDerivAt vLf (1 - Δ0) u0 :=
                  ((hasDerivAt_id' u0).add ((hhd0.const_sub p).const_mul M.tau)).congr_deriv (by field_simp; ring)
                have hcd : HasDerivAt cf (-(Δ0 / M.tau)) u0 := hhd0.const_sub p

                have hprior : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
                have hθ2 : (M.σθ ^ 2).toNNReal ≠ 0 := by
                  simp [hθ.ne']
                have hac : M.prior ≪ volume := by unfold Model.prior; exact gaussianReal_absolutelyContinuous _ hθ2
                have hne : ∀ a, ∀ᵐ v ∂M.prior, v ≠ a := fun a => by
                  rw [ae_iff]
                  simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
                  exact hac Real.volume_singleton
                set S := Set.Ioo vL (vL + M.tau * p) with hSdef
                set k1 := (1 - Δ0) / M.tau with hk1
                set k2 := Δ0 / M.tau / M.σε with hk2
                set F' : ℝ → ℝ := fun v => -(S.indicator (fun _ => k1) v) * stdNormalCDF ((v - c) / M.σε) +
                  (p - fr vL v) * (stdNormalPDF ((v - c) / M.σε) * k2) with hF'def
                have hfrd : ∀ v, v ≠ vL → v ≠ vL + M.tau * p →
                    HasDerivAt (fun u => p - fr (vLf u) v) (-(S.indicator (fun _ => k1) v)) u0 := by
                  intro v h1 h2
                  have hcont : ContinuousAt vLf u0 := hvLd.continuousAt
                  rcases lt_or_gt_of_ne h1 with h1 | h1
                  · rw [Set.indicator_of_notMem (by rw [hSdef, Set.mem_Ioo]; intro h; linarith [h.1]), neg_zero]
                    apply (hasDerivAt_const u0 (0:ℝ)).congr_of_eventuallyEq
                    have hev := hcont.tendsto.eventually (lt_mem_nhds (show v < vLf u0 by rw [hvL0]; exact h1))
                    filter_upwards [hev] with u hu
                    simp only [hfr]
                    have : (v - vLf u) / M.tau < 0 := div_neg_of_neg_of_pos (by linarith) htau
                    rw [min_eq_left (by linarith), max_eq_right hp0.le]; ring
                  · rcases lt_or_gt_of_ne h2 with h2 | h2
                    · rw [Set.indicator_of_mem (show v ∈ S from ⟨h1, h2⟩)]
                      have hev1 := hcont.tendsto.eventually (gt_mem_nhds (show vLf u0 < v by rw [hvL0]; exact h1))
                      have hev2 := hcont.tendsto.eventually
                        (lt_mem_nhds (show v - M.tau * p < vLf u0 by rw [hvL0]; linarith))
                      have hd : HasDerivAt (fun u => (v - vLf u) / M.tau) (-k1) u0 :=
                        ((hvLd.const_sub v).div_const M.tau).congr_deriv (by rw [hk1]; ring)
                      apply hd.congr_of_eventuallyEq
                      filter_upwards [hev1, hev2] with u hu1 hu2
                      simp only [hfr]
                      have e1 : 0 < (v - vLf u) / M.tau := div_pos (by linarith) htau
                      have e2 : (v - vLf u) / M.tau < p := by rw [div_lt_iff₀ htau]; linarith
                      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
                    · rw [Set.indicator_of_notMem (by rw [hSdef, Set.mem_Ioo]; intro h; linarith [h.2]), neg_zero]
                      apply (hasDerivAt_const u0 p).congr_of_eventuallyEq
                      have hev := hcont.tendsto.eventually
                        (gt_mem_nhds (show vLf u0 < v - M.tau * p by rw [hvL0]; linarith))
                      filter_upwards [hev] with u hu
                      simp only [hfr]
                      have e2 : p < (v - vLf u) / M.tau := by rw [lt_div_iff₀ htau]; linarith
                      rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
                have hΦd : ∀ v, HasDerivAt (fun u => stdNormalCDF ((v - cf u) / M.σε))
                    (stdNormalPDF ((v - c) / M.σε) * k2) u0 := by
                  intro v
                  have := (hΦderiv ((v - cf u0) / M.σε)).comp u0 ((hcd.const_sub v).div_const M.σε)
                  rw [hc0] at this
                  exact this.congr_deriv (by rw [hk2]; ring)
                have h_diff : ∀ᵐ v ∂M.prior, HasDerivAt (fun u => F u v) (F' v) u0 := by
                  filter_upwards [hne vL, hne (vL + M.tau * p)] with v h1 h2
                  have := (hfrd v h1 h2).mul (hΦd v)
                  refine this.congr_deriv ?_
                  beta_reduce
                  rw [hvL0, hc0]
                set L : ℝ := 2 / M.tau + p / (M.tau * M.σε) with hL
                have hLpos : 0 < L := by positivity
                have hfrl : ∀ a b v, |fr a v - fr b v| ≤ |a - b| / M.tau := by
                  intro a b v
                  simp only [hfr]
                  rw [max_comm 0, max_comm 0]
                  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
                  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
                  rw [show p - (v - a) / M.tau - (p - (v - b) / M.tau) = (a - b) / M.tau by field_simp; ring,
                    abs_div, abs_of_pos htau]
                have hfr0 : ∀ a v, 0 ≤ fr a v ∧ fr a v ≤ p := fun a v =>
                  ⟨le_max_left _ _, max_le hp0.le (min_le_left _ _)⟩
                have h_lipsch : ∀ᵐ v ∂M.prior, LipschitzOnWith (Real.nnabs ((fun _ => L) v)) (fun u => F u v) Set.univ := by
                  refine Eventually.of_forall fun v => (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
                  rw [Real.coe_nnabs, abs_of_pos hLpos, Real.dist_eq, Real.dist_eq]
                  have e : F x v - F y v = (fr (vLf y) v - fr (vLf x) v) * stdNormalCDF ((v - cf x) / M.σε) +
                      (p - fr (vLf y) v) * (stdNormalCDF ((v - cf x) / M.σε) - stdNormalCDF ((v - cf y) / M.σε)) := by
                    simp only [hFdef]; ring
                  rw [e]
                  have kv : |vLf y - vLf x| ≤ 2 * |x - y| := by
                    have : vLf y - vLf x = (y - x) + M.tau * (h x - h y) := by simp only [hvLf]; ring
                    rw [this]
                    refine (abs_add_le _ _).trans ?_
                    rw [abs_mul, abs_of_pos htau, abs_sub_comm y x]
                    have := hhabs x y
                    have : M.tau * |h x - h y| ≤ |x - y| := by
                      rw [le_div_iff₀ htau] at this; linarith
                    linarith
                  have k1' : |fr (vLf y) v - fr (vLf x) v| ≤ 2 * |x - y| / M.tau :=
                    (hfrl _ _ v).trans (div_le_div_of_nonneg_right kv htau.le)
                  have k2' : |stdNormalCDF ((v - cf x) / M.σε) - stdNormalCDF ((v - cf y) / M.σε)| ≤
                      |x - y| / (M.tau * M.σε) := by
                    refine (hΦlip _ _).trans ?_
                    rw [show (v - cf x) / M.σε - (v - cf y) / M.σε = (h x - h y) / M.σε by simp only [hcf]; ring,
                      abs_div, abs_of_pos hε, div_le_div_iff₀ hε (by positivity)]
                    have := hhabs x y
                    rw [le_div_iff₀ htau] at this
                    nlinarith
                  have k3 : |stdNormalCDF ((v - cf x) / M.σε)| ≤ 1 := by
                    rw [abs_of_pos (hΦpos _)]; exact hΦle1 _
                  have k4 : |p - fr (vLf y) v| ≤ p := by
                    rw [abs_of_nonneg (by linarith [(hfr0 (vLf y) v).2])]; linarith [(hfr0 (vLf y) v).1]
                  calc _ ≤ |fr (vLf y) v - fr (vLf x) v| * |stdNormalCDF ((v - cf x) / M.σε)| +
                        |p - fr (vLf y) v| * |stdNormalCDF ((v - cf x) / M.σε) - stdNormalCDF ((v - cf y) / M.σε)| := by
                        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
                    _ ≤ (2 * |x - y| / M.tau) * 1 + p * (|x - y| / (M.tau * M.σε)) :=
                        add_le_add (mul_le_mul k1' k3 (abs_nonneg _) (by positivity))
                          (mul_le_mul k4 k2' (abs_nonneg _) hp0.le)
                    _ = L * |x - y| := by rw [hL]; field_simp
                have hFc : ∀ u, Continuous (F u) := fun u => by
                  simp only [hFdef, hfr]
                  exact (continuous_const.sub (by fun_prop)).mul (hΦcont.comp (by fun_prop))
                have hF_int : Integrable (F u0) M.prior := by
                  refine Integrable.of_bound (hFc u0).aestronglyMeasurable p (Eventually.of_forall fun v => ?_)
                  rw [Real.norm_eq_abs]
                  simp only [hFdef]
                  rw [abs_mul, abs_of_nonneg (by linarith [(hfr0 (vLf u0) v).2]), abs_of_pos (hΦpos _)]
                  have := hfr0 (vLf u0) v
                  have := hΦle1 ((v - cf u0) / M.σε)
                  have := hΦpos ((v - cf u0) / M.σε)
                  nlinarith
                have hF'_meas : AEStronglyMeasurable F' M.prior := by
                  simp only [hF'def]
                  refine (((measurable_const.indicator measurableSet_Ioo).neg.mul
                    (hΦcont.comp (by fun_prop)).measurable).add ?_).aestronglyMeasurable
                  simp only [hfr]
                  exact Continuous.measurable (by
                    exact (continuous_const.sub (by fun_prop)).mul ((hφc.comp (by fun_prop)).mul continuous_const))
                obtain ⟨hF'int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (F' := F')
                  (x₀ := u0) (bound := fun _ => L) Filter.univ_mem
                  (Eventually.of_forall fun u => (hFc u).aestronglyMeasurable) hF_int hF'_meas h_lipsch
                  (integrable_const L) h_diff
                have hzero : ∫ v, F' v ∂M.prior = 0 := hmax.hasDerivAt_eq_zero hderiv

                have hpdf : ∀ x, gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal x =
                    stdNormalPDF ((M.θ - x) / M.σθ) / M.σθ := by
                  intro x
                  rw [gaussianPDFReal_def]
                  simp only [Real.coe_toNNReal _ (sq_nonneg M.σθ), stdNormalPDF]
                  rw [Real.sqrt_mul (by positivity) (M.σθ ^ 2), Real.sqrt_sq hθ.le]
                  have : -(x - M.θ) ^ 2 / (2 * M.σθ ^ 2) = -((M.θ - x) / M.σθ) ^ 2 / 2 := by field_simp; ring
                  rw [this]; field_simp
                have hv0 : 0 < M.σv2 := by unfold Model.σv2; positivity
                have hσ2 : M.σ ^ 2 = M.σε ^ 2 + M.σθ ^ 2 := Real.sq_sqrt hden.le
                have hsσ : s * M.σ = M.σε * M.σθ := by
                  rw [hs]; unfold sigmaV Model.σ
                  rw [← Real.sqrt_mul hv0.le, show M.σv2 * (M.σε ^ 2 + M.σθ ^ 2) = (M.σε * M.σθ) ^ 2 by
                    unfold Model.σv2; field_simp, Real.sqrt_sq (by positivity)]
                have hid : ∀ x, gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal x * stdNormalPDF ((x - c) / M.σε) =
                    M.σε * M.psi c * gaussianPDFReal (M.postMean c) M.σv2.toNNReal x := by
                  intro x
                  have hexp : Real.exp (-((M.θ - x) / M.σθ) ^ 2 / 2) * Real.exp (-((x - c) / M.σε) ^ 2 / 2) =
                      Real.exp (-((M.θ - c) / M.σ) ^ 2 / 2) * Real.exp (-(x - M.postMean c) ^ 2 / (2 * M.σv2)) := by
                    rw [← Real.exp_add, ← Real.exp_add]
                    congr 1
                    rw [div_pow (M.θ - c), hσ2]
                    unfold Model.postMean Model.tau Model.σv2
                    field_simp
                    ring
                  rw [hpdf, gaussianPDFReal_def, Real.coe_toNNReal _ hv0.le, Real.sqrt_mul (by positivity) M.σv2]
                  unfold Model.psi stdNormalPDF
                  rw [show Real.sqrt M.σv2 = s from rfl]
                  have hS : 0 < Real.sqrt (2 * Real.pi) := by positivity
                  have hE4' : Real.exp (-((x - M.postMean c) ^ 2 / (2 * M.σv2))) =
                      Real.exp (-(x - M.postMean c) ^ 2 / (2 * M.σv2)) := by congr 1; ring
                  generalize Real.exp (-((M.θ - x) / M.σθ) ^ 2 / 2) = E1 at hexp ⊢
                  generalize Real.exp (-((x - c) / M.σε) ^ 2 / 2) = E2 at hexp ⊢
                  generalize Real.exp (-((M.θ - c) / M.σ) ^ 2 / 2) = E3 at hexp ⊢
                  generalize Real.exp (-(x - M.postMean c) ^ 2 / (2 * M.σv2)) = E4 at hexp hE4' ⊢
                  field_simp
                  linear_combination (M.σ * s) * hexp + (E3 * E4) * hsσ - (E3 * M.σε * M.σθ) * hE4'

                have i2 : Integrable (fun v => (p - fr vL v) * (stdNormalPDF ((v - c) / M.σε) * k2)) M.prior := by
                  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by
                    simp only [hfr]
                    exact (continuous_const.sub (by fun_prop)).mul ((hφc.comp (by fun_prop)).mul continuous_const)))
                    (p * |k2|) (Eventually.of_forall fun v => ?_)
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith [(hfr0 vL v).2] : 0 ≤ p - fr vL v),
                    abs_of_pos (hφpos _)]
                  have hk := abs_nonneg k2
                  have a1 : (p - fr vL v) * (stdNormalPDF ((v - c) / M.σε) * |k2|) ≤
                      p * (stdNormalPDF ((v - c) / M.σε) * |k2|) :=
                    mul_le_mul_of_nonneg_right (by linarith [(hfr0 vL v).1]) (mul_nonneg (hφpos _).le hk)
                  have a2 : p * (stdNormalPDF ((v - c) / M.σε) * |k2|) ≤ p * (1 * |k2|) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hφle _) hk) hp0.le
                  linarith [show p * (1 * |k2|) = p * |k2| by ring]
                have i1 : Integrable (fun v => -(S.indicator (fun _ => k1) v) * stdNormalCDF ((v - c) / M.σε)) M.prior :=
                  (hF'int.sub i2).congr (Eventually.of_forall fun v => by simp only [Pi.sub_apply, hF'def]; ring)
                have hsplit : ∫ v, F' v ∂M.prior =
                    -(∫ v, S.indicator (fun _ => k1) v * stdNormalCDF ((v - c) / M.σε) ∂M.prior) +
                      ∫ v, (p - fr vL v) * (stdNormalPDF ((v - c) / M.σε) * k2) ∂M.prior := by
                  simp only [hF'def]
                  rw [integral_add i1 i2, ← integral_neg]
                  congr 1
                  congr 1; funext v; ring
                set I := ∫ w in vL..(vL + M.tau * p), stdNormalCDF ((w - c) / M.σε) *
                  (stdNormalPDF ((M.θ - w) / M.σθ) / M.σθ) with hI
                have T1 : ∫ v, S.indicator (fun _ => k1) v * stdNormalCDF ((v - c) / M.σε) ∂M.prior = k1 * I := by
                  unfold Model.prior
                  rw [integral_gaussianReal_eq_integral_smul hθ2]
                  have : ∀ x, gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal x •
                      (S.indicator (fun _ => k1) x * stdNormalCDF ((x - c) / M.σε)) =
                      S.indicator (fun w => k1 * (stdNormalCDF ((w - c) / M.σε) *
                        (stdNormalPDF ((M.θ - w) / M.σθ) / M.σθ))) x := by
                    intro x
                    by_cases hx : x ∈ S
                    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, hpdf]; ring
                    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_eq_mul]; ring
                  simp_rw [this]
                  rw [integral_indicator measurableSet_Ioo, integral_const_mul, hI,
                    intervalIntegral.integral_of_le (by linarith [mul_pos htau hp0]), integral_Ioc_eq_integral_Ioo]
                have T2 : ∫ v, (p - fr vL v) * (stdNormalPDF ((v - c) / M.σε) * k2) ∂M.prior =
                    k2 * (M.σε * M.psi c * c) := by
                  unfold Model.prior
                  rw [integral_gaussianReal_eq_integral_smul hθ2]
                  have : ∀ x, gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal x •
                      ((p - fr vL x) * (stdNormalPDF ((x - c) / M.σε) * k2)) =
                      (k2 * (M.σε * M.psi c)) * (gaussianPDFReal (M.postMean c) M.σv2.toNNReal x • (p - fr vL x)) := by
                    intro x
                    rw [smul_eq_mul, smul_eq_mul]
                    linear_combination (k2 * (p - fr vL x)) * hid x
                  simp_rw [this]
                  rw [integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv2]
                  have hfrI : Integrable (fr vL) (gaussianReal (M.postMean c) M.σv2.toNNReal) := by
                    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by simp only [hfr]; fun_prop)) p
                      (Eventually.of_forall fun v => ?_)
                    rw [Real.norm_eq_abs, abs_of_nonneg (hfr0 vL v).1]; exact (hfr0 vL v).2
                  rw [integral_sub (integrable_const p) hfrI, integral_const]
                  have hc' : c + ∫ x, fr vL x ∂(gaussianReal (M.postMean c) M.σv2.toNNReal) = p := by
                    have := hF.2.2
                    unfold Model.condReward Model.posterior at this
                    simp only [hrcform] at this
                    exact this
                  simp only [probReal_univ, one_smul]
                  rw [show p - ∫ x, fr vL x ∂(gaussianReal (M.postMean c) M.σv2.toNNReal) = c by linarith]
                  ring
                have e := hzero
                rw [hsplit, T1, T2] at e
                have e1 : (1 - Δ0) / M.tau * I = Δ0 / M.tau / M.σε * (M.σε * M.psi c * c) := by
                  rw [hk1, hk2] at e; linarith
                have e2 : (1 - Δ0) * I = Δ0 * (c * M.psi c) := by
                  have := congrArg (fun t => t * M.tau) e1
                  field_simp at this
                  linear_combination this
                rw [show 1 + stdNormalCDF ((vL - M.postMean c) / s) - stdNormalCDF ((vL + M.tau * p - M.postMean c) / s)
                  = 1 - Δ0 by rw [hΔ0]; ring]
                rw [div_eq_div_iff hΔ0pos.ne' (by linarith)]
                linear_combination e2
              obtain ⟨vL0, c0, hfeas0, hbest0⟩ := hexist
              -- Corner cutoffs (constant rewards `p` or `0`) are strictly worse than the best
              -- saturated linear reward: rewards are profitable under Assumption 1.
              have hcorner : ∀ rhat c, FeasibleRC M p rhat c → ¬ (0 < c ∧ c < p) →
                  M.expectedProfit p rhat c <
                    M.expectedProfit p (rcProgram M p vL0 (vL0 + M.tau * p)) c0 := by
                intro r c hF hc
                have hrc : Continuous r := by obtain ⟨D, hD, -⟩ := hF.2.1; exact hD.1
                have hpost : IsProbabilityMeasure (M.posterior c) := by unfold Model.posterior; infer_instance
                have hrI : Integrable r (M.posterior c) := by
                  exact Integrable.of_bound hrc.aestronglyMeasurable p (Eventually.of_forall fun v => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hF.1 v).1]; exact (hF.1 v).2)
                have hint : ∫ v, (p - r v) ∂(M.posterior c) = c := by
                  rw [integral_sub (integrable_const p) hrI, integral_const]
                  have := hF.2.2; unfold Model.condReward at this
                  simp; linarith
                have hθ2 : (M.σθ ^ 2).toNNReal ≠ 0 := by simp [hθ.ne']
                have hpos : 0 < M.expectedProfit p (rcProgram M p vL0 (vL0 + M.tau * p)) c0 := by
                  obtain ⟨vL1, hvL1⟩ := hexistVL (p/2) (by linarith) (by linarith)
                  have hF1 : FeasibleRC M p (rcProgram M p vL1 (vL1 + M.tau * p)) (p/2) :=
                    ⟨(hrcRC vL1).1, (hrcRC vL1).2, hvL1⟩
                  refine lt_of_lt_of_le ?_ (hbest0 vL1 (p/2) hF1)
                  unfold Model.expectedProfit
                  have hfc : Continuous (rcProgram M p vL1 (vL1 + M.tau * p)) := by
                    rw [show rcProgram M p vL1 (vL1 + M.tau * p) = fun v => max 0 (min p (p - (v - vL1) / M.tau))
                      from funext (hrcform vL1)]; fun_prop
                  have hnn : ∀ v, 0 ≤ (p - rcProgram M p vL1 (vL1 + M.tau * p) v) * M.salesVolume (p/2) v :=
                    fun v => mul_nonneg (by linarith [(hF1.1 v).2]) (hΦpos _).le
                  have hI : Integrable (fun v => (p - rcProgram M p vL1 (vL1 + M.tau * p) v) * M.salesVolume (p/2) v) M.prior := by
                    unfold Model.prior
                    refine Integrable.of_bound ((continuous_const.sub hfc).mul (hsVc _)).aestronglyMeasurable p
                      (Eventually.of_forall fun v => ?_)
                    have h1 := hF1.1 v
                    have h2 : 0 ≤ M.salesVolume (p/2) v := (hΦpos _).le
                    have h3 : M.salesVolume (p/2) v ≤ 1 := hΦle1 _
                    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [h1.2]) h2)]
                    nlinarith [h1.1, h1.2]
                  rw [integral_pos_iff_support_of_nonneg hnn hI]
                  have hsub : Set.Ioi vL1 ⊆ Function.support
                      (fun v => (p - rcProgram M p vL1 (vL1 + M.tau * p) v) * M.salesVolume (p/2) v) := by
                    intro v hv
                    simp only [Function.mem_support]
                    refine (mul_pos ?_ (hΦpos _)).ne'
                    rw [hrcform]
                    have hv' : vL1 < v := hv
                    have h1 : 0 < (v - vL1) / M.tau := div_pos (by linarith) htau
                    have h2 : max 0 (min p (p - (v - vL1) / M.tau)) < p :=
                      max_lt hp0 (min_lt_of_right_lt (by linarith))
                    linarith
                  refine lt_of_lt_of_le ?_ (measure_mono hsub)
                  have hac : (volume : Measure ℝ) ≪ M.prior := by
                    unfold Model.prior; exact gaussianReal_absolutelyContinuous' _ hθ2
                  refine pos_iff_ne_zero.mpr fun h0 => ?_
                  have := hac h0
                  simp at this
                rcases not_and_or.mp hc with h | h
                · push Not at h
                  have hc0 : 0 ≤ c := by
                    rw [← hint]; exact integral_nonneg fun v => by have := (hF.1 v).2; simp only [Pi.zero_apply]; linarith
                  have hc0' : c = 0 := le_antisymm h hc0
                  have hrp := hzero c (fun v => p - r v) (continuous_const.sub hrc)
                    (fun v => by linarith [(hF.1 v).2]) ((integrable_const p).sub hrI) (by rw [hint, hc0'])
                  have : M.expectedProfit p r c = 0 := by
                    unfold Model.expectedProfit
                    have e : ∀ v, p - r v = 0 := hrp
                    simp [e]
                  rw [this]; exact hpos
                · push Not at h
                  have hcle : c ≤ p := by
                    rw [← hint]
                    have : ∫ v, (p - r v) ∂(M.posterior c) ≤ ∫ _v, p ∂(M.posterior c) :=
                      integral_mono ((integrable_const p).sub hrI) (integrable_const p)
                        (fun v => by have := (hF.1 v).1; simp only; linarith)
                    simpa using this
                  have hcp : c = p := le_antisymm hcle h
                  have hr0 := hzero c r hrc (fun v => (hF.1 v).1) hrI (by
                    have := hF.2.2; unfold Model.condReward at this; linarith)
                  have hrfun : r = fun _ => 0 := funext hr0
                  subst hrfun
                  rw [hcp]
                  obtain ⟨vL1, c1, hF1, hgt⟩ := hprof1
                  exact hgt.trans_le (hbest0 vL1 c1 hF1)
              have hopt0 : IsOptimalRC M p (rcProgram M p vL0 (vL0 + M.tau * p)) c0 := by
                refine ⟨hfeas0, fun rhat' c' hf' => ?_⟩
                by_cases hc' : 0 < c' ∧ c' < p
                · obtain ⟨vL', hf'', hle, -⟩ := hreduce rhat' c' hf' hc'.1 hc'.2
                  exact hle.trans (hbest0 vL' c' hf'')
                · exact (hcorner rhat' c' hf' hc').le
              refine ⟨⟨_, _, hopt0⟩, fun rhat c hopt => ?_⟩
              have hc : 0 < c ∧ c < p := by
                by_contra hc
                exact absurd (hopt.2 _ _ hopt0.1) (not_le.mpr (hcorner rhat c hopt.1 hc))
              obtain ⟨vL, hfL, hle, heq⟩ := hreduce rhat c hopt.1 hc.1 hc.2
              have hEq : M.expectedProfit p rhat c =
                  M.expectedProfit p (rcProgram M p vL (vL + M.tau * p)) c :=
                le_antisymm hle (hopt.2 _ _ hfL)
              have hr := heq hEq
              have hrfun : rhat = rcProgram M p vL (vL + M.tau * p) := funext hr
              subst hrfun
              refine ⟨vL, vL + M.tau * p, fun v => rfl, hfoc vL c hopt, by ring, hindiff vL c hfL⟩)
