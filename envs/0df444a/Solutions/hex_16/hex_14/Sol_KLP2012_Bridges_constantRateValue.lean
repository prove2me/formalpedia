-- Prove2me | solution 1 for KLP2012.Bridges.constantRateValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:34:57.79682+00:00
-- url     : https://prove2.me/submissions/3f1f6e03-75ec-4374-bdd9-823a18bc55a4

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_ce.hex_74.Thm_KLP2012_Bridges_classicalLowerValue
import Theorems.hex_da.hex_15.Thm_KLP2012_Bridges_zeroThresholdValueGlobal
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem constantRateCash (q δ : ℝ) (hq : 0<q) (T : ℝ≥0∞) :
    (∫ t in {t : ℝ | 0≤t ∧ ENNReal.ofReal t<T},Real.exp (-q*t)*δ) =
      (δ/q)*(1-(if T<⊤ then Real.exp (-q*T.toReal) else 0)) := by
  by_cases ht : T=⊤
  · subst T
    have e : {t : ℝ | 0≤t ∧ ENNReal.ofReal t<⊤}=Ici 0 := by ext t; exact ⟨And.left,fun h=>⟨h,ENNReal.ofReal_lt_top⟩⟩
    rw [e,←restrict_Ioi_eq_restrict_Ici,integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hq)]
    simp only [mul_zero,Real.exp_zero,lt_self_iff_false,ite_false,sub_zero,mul_one]
    ring
  · lift T to ℝ≥0 using ht with a ha
    have he : {t : ℝ | 0≤t ∧ ENNReal.ofReal t < (a : ℝ≥0∞)} = Ico 0 (a:ℝ) := by
      ext t
      constructor
      · rintro ⟨ht,hrt⟩
        exact ⟨ht,(ENNReal.ofReal_lt_coe_iff ht).mp hrt⟩
      · rintro ⟨ht,hrt⟩
        exact ⟨ht,(ENNReal.ofReal_lt_coe_iff ht).mpr hrt⟩
    have H : (∫ t in (0:ℝ)..(a:ℝ),Real.exp (-q*t)*δ) =
        ∫ t in Ioc (0:ℝ) (a:ℝ),Real.exp (-q*t)*δ :=
      intervalIntegral.integral_of_le (f:=fun t : ℝ=>Real.exp (-q*t)*δ) a.2
    rw [he,integral_Ico_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,←H,
      if_pos ENNReal.coe_lt_top,ENNReal.coe_toReal]
    have hd (y : ℝ) : HasDerivAt (fun z=>Real.exp (-q*z)*δ/(-q)) (Real.exp (-q*y)*δ) y := by
      have H := (((hasDerivAt_id y).const_mul (-q)).exp.mul_const δ).div_const (-q)
      have he : Real.exp (-q*y)*(-q)*δ/(-q)=Real.exp (-q*y)*δ := by
        field_simp [hq.ne']
      simpa only [id_eq,mul_one,he] using H
    have hI : IntervalIntegrable (fun z=>Real.exp (-q*z)*δ) volume 0 a :=
      (show Continuous (fun z : ℝ=>Real.exp (-q*z)*δ) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>hd y) hI]
    simp only [mul_zero,Real.exp_zero,one_mul]
    field_simp [hq.ne']
    ring

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q p φ : ℝ) (hδ : KLP2012.Standing X δ) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : KLP2012.IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hp : KLP2012.IsRoot X.ψ q p)
    (hφ : KLP2012.IsRoot (fun θ=>X.ψ θ-δ*θ) q φ)
    (x : ℝ) (hx : 0≤x) :
    KLP2012.AdmissibleRate X x δ (fun _ _=>δ) ∧
    KLP2012.strategyValue X q x δ (fun _ _=>δ)=KLP2012.refractionValue V W q δ φ 0 x := by
  let l (_ : ℝ≥0) (_ : Ω) := δ
  have hCum (t : ℝ≥0) (ω : Ω) : KLP2012.cumulative l t ω=δ*(t:ℝ) := by
    simp only [KLP2012.cumulative,l,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  have hA : KLP2012.AdmissibleRate X x δ l := by
    refine ⟨measurable_const,fun _ _=>⟨hδ.1.le,le_rfl⟩,?_⟩
    intro t
    have e : KLP2012.cumulative l t = fun _ : Ω=>δ*(t:ℝ) := funext (hCum t)
    rw [e]
    exact measurable_const
  refine ⟨hA,?_⟩
  obtain ⟨Y,hY,hσ,hν,hΨ,hd⟩ := RefractedLevy2010.Bridges.subtractDeterministicDrift X δ
  have hBV : Y.BoundedVariation ↔ X.BoundedVariation := by
    unfold SpectrallyNegativeLevy.BoundedVariation
    rw [hσ,hν]
  have hYN : ¬ (Y.BoundedVariation ∧ Y.drift≤0) := by
    rintro ⟨ha,hb⟩
    rw [hd] at hb
    linarith [hδ.2 (hBV.mp ha)]
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hΨ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hΨ] using H)
  have hφY : RefractedLevy2010.IsRoot Y.ψ q φ := by
    have e : Y.ψ = fun θ=>X.ψ θ-δ*θ := funext hΨ
    rw [e]
    exact hφ
  have hR (ω : Ω) : KLP2012.ruinTime X x l ω=RefractedLevy2010.lower Y.X (-x) ω := by
    unfold KLP2012.ruinTime RefractedLevy2010.lower
    congr 1
    funext t
    have e : KLP2012.riskProcess X x l t ω < 0 ↔ Y.X t ω< -x := by
      rw [KLP2012.riskProcess,hCum,hY]
      constructor <;> intro h <;> linarith
    simp only [e]
  have ⟨hLm,hLe⟩ := KLP2012.Bridges.classicalLowerValue Y hYN q hq φ hφY V hVY x hx
  let g (ω : Ω) := if RefractedLevy2010.lower Y.X (-x) ω<⊤ then
    Real.exp (-q*(RefractedLevy2010.lower Y.X (-x) ω).toReal) else 0
  have hgm : Measurable g :=
    ((measurable_const.mul hLm.ennreal_toReal).exp).ite (measurableSet_lt hLm measurable_const) measurable_const
  haveI := X.isProbability
  have hgi : Integrable g P := by
    apply (integrable_const (1:ℝ)).mono' hgm.aestronglyMeasurable
    filter_upwards [] with ω
    dsimp only [g]
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      change Real.exp _≤1
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) ENNReal.toReal_nonneg)
    · simp
  have hgE : (∫ ω,g ω ∂P)=RefractedLevy2010.exitValue P q (RefractedLevy2010.lower Y.X (-x)) univ := by
    unfold RefractedLevy2010.exitValue
    simp [g]
  change KLP2012.strategyValue X q x δ l=_
  have hInner (ω : Ω) :
      (∫ t in {t : ℝ | 0≤t ∧ ENNReal.ofReal t<KLP2012.ruinTime X x l ω},
        Real.exp (-q*t)*l t.toNNReal ω)=(δ/q)*(1-g ω) := by
    rw [hR]
    exact constantRateCash q δ hq _
  unfold KLP2012.strategyValue
  simp_rw [hInner]
  change (∫ ω,(δ/q)*(1-g ω) ∂P)=_
  rw [integral_const_mul,integral_sub (integrable_const _) hgi,integral_const,
    Measure.real,measure_univ,ENNReal.toReal_one,one_smul,hgE,hLe,
    KLP2012.Bridges.zeroThresholdValueGlobal X δ q p φ hδ hq W V hW hV hp hφ]
  unfold Zscale Noba2018.Periodic.Wbar
  field_simp [hq.ne']
  ring
