-- Prove2me | solution 1 for RefractedLevy2010.Bridges.exponentialMomentLimitFromSquareBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:41.912575+00:00
-- url     : https://prove2.me/submissions/bc2d9217-0d28-4c0e-ab9b-473b51b7e675

import Mathlib

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ) (hFm : ∀ n, Measurable (F n)) (hfm : Measurable f)
    (hn : ∀ n ω, 0≤F n ω) (hf : ∀ ω,0≤f ω)
    (hL : ∀ᵐ ω ∂P,Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (hI : ∀ n,Integrable (fun ω => (F n ω)^2) P)
    (C : ℝ) (hC : 0≤C)
    (hB : ∀ᶠ n in atTop,(∫ ω,(F n ω)^2 ∂P)≤C) :
    Integrable f P ∧ Tendsto (fun n => ∫ ω,F n ω ∂P) atTop (𝓝 (∫ ω,f ω ∂P)) := by
  have hEn (n : ℕ) :
      ∫⁻ ω,ENNReal.ofReal ((F n ω)^2) ∂P = ENNReal.ofReal (∫ ω,(F n ω)^2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hI n) (.of_forall fun _ => sq_nonneg _)).symm
  have hPow : ∫⁻ ω,ENNReal.ofReal ((f ω)^2) ∂P ≤ ENNReal.ofReal C := by
    have H := lintegral_liminf_le' (u := atTop) (μ := P) (f := fun n ω => ENNReal.ofReal ((F n ω)^2))
      (fun n => ((hFm n).pow_const 2).ennreal_ofReal.aemeasurable)
    have hVal : (fun ω => liminf (fun n => ENNReal.ofReal ((F n ω)^2)) atTop) =ᵐ[P]
        fun ω => ENNReal.ofReal (f ω^2) := by
      filter_upwards [hL] with ω hw
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hw.pow 2)).liminf_eq
    rw [lintegral_congr_ae hVal] at H
    refine H.trans (liminf_le_of_frequently_le ?_)
    apply Eventually.frequently
    filter_upwards [hB] with n hn
    rw [hEn]
    exact ENNReal.ofReal_le_ofReal hn
  have hfi₂ : Integrable (fun ω => f ω^2) P := by
    refine ⟨(hfm.pow_const 2).aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg (f _))]
    exact hPow.trans_lt ENNReal.ofReal_lt_top
  have hs (x : ℝ) : x ≤ 1+x^2 := by nlinarith [sq_nonneg (x-1/2)]
  have hFin (n : ℕ) : Integrable (F n) P :=
    ((integrable_const (1:ℝ)).add (hI n)).mono' (hFm n).aestronglyMeasurable
      (.of_forall fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hn n ω),Pi.add_apply] using hs (F n ω))
  have hFi : Integrable f P :=
    ((integrable_const (1:ℝ)).add hfi₂).mono' hfm.aestronglyMeasurable
      (.of_forall fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hf ω),Pi.add_apply] using hs (f ω))
  have hSq : (∫ ω,(f ω)^2 ∂P)≤C := by
    have h := ofReal_integral_eq_lintegral_ofReal hfi₂ (.of_forall fun _ => sq_nonneg _)
    rw [← h] at hPow
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hPow
  refine ⟨hFi,Metric.tendsto_nhds.mpr ?_⟩
  intro e he
  obtain ⟨R,hR,hR'⟩ : ∃ R : ℝ,0<R ∧ C/R<e/3 := by
    refine ⟨max 1 (4*C/e+1),?_ ,?_⟩
    · exact zero_lt_one.trans_le (le_max_left _ _)
    · apply (div_lt_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mpr
      have h := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (4*C/e+1)) (by positivity : 0≤e/3)
      rw [mul_add,mul_one,show e/3*(4*C/e)=4*C/3 by field_simp] at h
      linarith
  let cap (x : ℝ) := min x R
  have hCap (x : ℝ) (hx : 0≤x) : 0≤cap x ∧ cap x≤R := ⟨le_min hx hR.le,min_le_right _ _⟩
  have hCint (g : Ω → ℝ) (hm : Measurable g) (hg : ∀ ω,0≤g ω) :
      Integrable (fun ω => cap (g ω)) P :=
    (integrable_const R).mono' ((hm.min measurable_const).aestronglyMeasurable)
      (.of_forall fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hCap _ (hg _)).1]
        using (hCap _ (hg _)).2)
  have hClim : Tendsto (fun n => ∫ ω,cap (F n ω) ∂P) atTop (𝓝 (∫ ω,cap (f ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => R)
    · exact fun n => (hCint _ (hFm n) (hn n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => .of_forall fun ω => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hCap _ (hn n ω)).1] using (hCap _ (hn n ω)).2
    · exact hL.mono fun ω h => h.min tendsto_const_nhds
  have hTail (g : Ω → ℝ) (hg : ∀ ω,0≤g ω)
      (hgi : Integrable g P) (hgm : Measurable g)
      (hg₂ : Integrable (fun ω => (g ω)^2) P) (hgB : (∫ ω,(g ω)^2 ∂P)≤C) :
      |(∫ ω,g ω ∂P)-(∫ ω,cap (g ω) ∂P)| ≤ C/R := by
    rw [← integral_sub hgi (hCint g hgm hg),abs_of_nonneg
      (integral_nonneg fun ω => sub_nonneg.mpr (min_le_left _ _))]
    refine (integral_mono (hgi.sub (hCint g hgm hg)) (hg₂.div_const R) fun ω => ?_).trans ?_
    · change g ω-min (g ω) R ≤ (g ω)^2/R
      by_cases h : g ω ≤ R
      · rw [min_eq_left h,sub_self]; positivity
      · rw [min_eq_right (le_of_not_ge h)]
        apply (le_div_iff₀ hR).mpr
        nlinarith [mul_nonneg (hg ω) (sub_nonneg.mpr (le_of_not_ge h)),sq_nonneg R]
    · rw [integral_div]
      exact div_le_div_of_nonneg_right hgB hR.le
  filter_upwards [hB,Metric.tendsto_nhds.mp hClim (e/3) (by positivity)] with n hBn hCn
  rw [Real.dist_eq] at hCn ⊢
  have H := hTail (F n) (hn n) (hFin n) (hFm n) (hI n) hBn
  have H' := hTail f hf hFi hfm hfi₂ hSq
  let u := ∫ ω,F n ω ∂P
  let v := ∫ ω,cap (F n ω) ∂P
  let w := ∫ ω,cap (f ω) ∂P
  let z := ∫ ω,f ω ∂P
  change |u-z|<e
  calc
    |u-z| = |(u-v)+(v-w)+(w-z)| := by congr 1; ring
    _ ≤ |u-v|+|v-w|+|w-z| := (abs_add_le _ _).trans
      (add_le_add_left (abs_add_le _ _) _)
    _ < e := by rw [abs_sub_comm w z]; linarith
