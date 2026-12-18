-- Prove2me | solution 1 for PersuasionStopping.CentralBank.tailCensor_multipliers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:04:34.775685+00:00
-- url     : https://prove2.me/submissions/97e7ac3b-78b8-49d7-976c-93c616bc0126

import Mathlib
import Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank
import Theorems.hex_df.hex_c8.Thm_PersuasionStopping_CentralBank_tailCensor_props

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace TCM
open PersuasionStopping PersuasionStopping.CentralBank

noncomputable def clamp (T t : ℝ) : ℝ := max 0 (min t T)

lemma clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma clamp_of_mem {T t : ℝ} (h : t ∈ Icc 0 T) : clamp T t = t := by
  unfold clamp; rw [min_eq_left h.2, max_eq_right h.1]

lemma clamp_of_ge {T t : ℝ} (hT : 0 ≤ T) (h : T ≤ t) : clamp T t = T := by
  unfold clamp; rw [min_eq_right h, max_eq_right hT]

lemma continuous_clamp (T : ℝ) : Continuous (clamp T) := by
  unfold clamp; fun_prop

structure Dat where
  r : ℝ
  θl : ℝ
  dens : ℝ → ℝ
  T : ℝ
  β0 : ℝ
  α : ℝ → ℝ
  β : ℝ → ℝ
  Tbar : ℝ
  hr : 0 < r
  hθ0 : 0 ≤ θl
  hθ1 : θl < 1
  hT : 0 < T
  hTbar : T ≤ Tbar
  hβ0 : θl ≤ β0
  hαc : ContinuousOn α (Icc 0 T)
  hβc : ContinuousOn β (Icc 0 T)
  hαa : AntitoneOn α (Icc 0 T)
  hβm : MonotoneOn β (Icc 0 T)
  hab : ∀ t ∈ Icc 0 T, α t ≤ 1 / 2 ∧ 1 / 2 ≤ β t
  hode : ∀ t ∈ Ioo 0 T, α t < 1 / 2 ∧ HasDerivAt β (betaRHS r (α t) (β t)) t
  hαT : α T = 0
  hβT : β T = 1
  hβ00 : β 0 = β0

namespace Dat
variable (D : Dat)

noncomputable def bb (t : ℝ) : ℝ := D.β (clamp D.T t)
noncomputable def KK (t : ℝ) : ℝ := (D.bb t - D.θl) / (D.r * D.bb t)
noncomputable def kk (t : ℝ) : ℝ :=
  if t ∈ Ioo 0 D.T then
    D.θl * betaRHS D.r (D.α (clamp D.T t)) (D.β (clamp D.T t)) / (D.r * D.bb t ^ 2) else 0
noncomputable def ll (t : ℝ) : ℝ := exp (D.r * t) * (D.kk t + D.r * D.KK t)
noncomputable def c0 : ℝ := if D.β0 = 1 / 2 then 0 else 1
noncomputable def kap (m : ℝ) : ℝ := D.β0 + D.c0 * (m - D.β0)
noncomputable def GG (m t : ℝ) : ℝ :=
  (m - D.θl) * t + D.KK t * (max m (1 / 2) - m) + D.KK 0 * (m - D.kap m) -
    m * D.r * ∫ x in (0 : ℝ)..t, D.KK x
noncomputable def DD (m t : ℝ) : ℝ :=
  (m - D.θl) + D.kk t * (max m (1 / 2) - m) - m * D.r * D.KK t
noncomputable def Gam (m : ℝ) : ℝ := sSup ((fun t => D.GG m t) '' Icc 0 D.T)

lemma bb_cont : Continuous D.bb :=
  D.hβc.comp_continuous (continuous_clamp D.T) (clamp_mem D.hT.le)

lemma bb_bounds (t : ℝ) : 1 / 2 ≤ D.bb t ∧ D.bb t ≤ 1 ∧ D.β0 ≤ D.bb t := by
  have hm := clamp_mem D.hT.le t
  refine ⟨(D.hab _ hm).2, ?_, ?_⟩
  · rw [← D.hβT]; exact D.hβm hm ⟨D.hT.le, le_rfl⟩ hm.2
  · rw [← D.hβ00]; exact D.hβm ⟨le_rfl, D.hT.le⟩ hm hm.1

lemma bb_pos (t : ℝ) : 0 < D.bb t := by linarith [(D.bb_bounds t).1]

lemma bb_of_mem {t : ℝ} (h : t ∈ Icc 0 D.T) : D.bb t = D.β t := by
  unfold bb; rw [clamp_of_mem h]

lemma bb_of_ge {t : ℝ} (h : D.T ≤ t) : D.bb t = 1 := by
  unfold bb; rw [clamp_of_ge D.hT.le h, D.hβT]

lemma bb_zero : D.bb 0 = D.β0 := by
  rw [D.bb_of_mem ⟨le_rfl, D.hT.le⟩, D.hβ00]

lemma KK_cont : Continuous D.KK := by
  unfold KK
  exact (D.bb_cont.sub continuous_const).div (continuous_const.mul D.bb_cont)
    (fun x => (mul_pos D.hr (D.bb_pos x)).ne')

lemma rKK (t : ℝ) : D.r * D.KK t = 1 - D.θl / D.bb t := by
  unfold KK
  have := D.bb_pos t; have := D.hr
  field_simp

lemma KK_nonneg (t : ℝ) : 0 ≤ D.KK t := by
  unfold KK
  have := D.bb_bounds t; have := D.hβ0
  exact div_nonneg (by linarith) (mul_pos D.hr (D.bb_pos t)).le

lemma rKK_le (t : ℝ) : D.r * D.KK t ≤ 1 := by
  rw [D.rKK]; have := div_nonneg D.hθ0 (D.bb_pos t).le; linarith

lemma KK_of_ge {t : ℝ} (h : D.T ≤ t) : D.KK t = (1 - D.θl) / D.r := by
  unfold KK; rw [D.bb_of_ge h, mul_one]

lemma KK_zero : D.KK 0 = (D.β0 - D.θl) / (D.r * D.β0) := by
  unfold KK; rw [D.bb_zero]

lemma kk_nonneg (t : ℝ) : 0 ≤ D.kk t := by
  unfold kk
  split_ifs with h
  · have hm : t ∈ Icc 0 D.T := Ioo_subset_Icc_self h
    rw [clamp_of_mem hm]
    have h1 := (D.hode t h).1
    have h2 := (D.hab t hm).2
    unfold betaRHS
    apply div_nonneg _ (by have := D.bb_pos t; have := D.hr; positivity)
    apply mul_nonneg D.hθ0
    apply mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) D.hr.le) (by linarith)
  · exact le_rfl

lemma KK_hasDerivAt {x : ℝ} (hx : x ∈ Ioo 0 D.T) : HasDerivAt D.KK (D.kk x) x := by
  have hm : x ∈ Icc 0 D.T := Ioo_subset_Icc_self hx
  have hev : D.bb =ᶠ[𝓝 x] D.β := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact D.bb_of_mem (Ioo_subset_Icc_self hy)
  have hb : HasDerivAt D.bb (betaRHS D.r (D.α x) (D.β x)) x :=
    (D.hode x hx).2.congr_of_eventuallyEq hev
  have hbx : D.bb x = D.β x := D.bb_of_mem hm
  have hpos : D.r * D.bb x ≠ 0 := (mul_pos D.hr (D.bb_pos x)).ne'
  have h := (hb.sub_const D.θl).div (hb.const_mul D.r) hpos
  unfold KK
  refine h.congr_deriv ?_
  unfold kk
  rw [if_pos hx, clamp_of_mem hm, ← hbx]
  have := D.bb_pos x; have := D.hr
  field_simp
  ring

lemma KK_right {x : ℝ} (hx : 0 < x) : HasDerivWithinAt D.KK (D.kk x) (Ioi x) x := by
  by_cases hxT : x < D.T
  · exact (D.KK_hasDerivAt ⟨hx, hxT⟩).hasDerivWithinAt
  · push Not at hxT
    have hk : D.kk x = 0 := by unfold kk; rw [if_neg (fun h => absurd h.2 (not_lt.2 hxT))]
    rw [hk]
    exact (hasDerivWithinAt_const x (Ioi x) ((1 - D.θl) / D.r)).congr
      (fun y hy => D.KK_of_ge (hxT.trans (le_of_lt hy))) (D.KK_of_ge hxT)

lemma ll_nonneg (t : ℝ) : 0 ≤ D.ll t := by
  unfold ll
  exact mul_nonneg (exp_pos _).le (add_nonneg (D.kk_nonneg t) (mul_nonneg D.hr.le (D.KK_nonneg t)))

lemma eK_right {x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt (fun t => exp (D.r * t) * D.KK t) (D.ll x) (Ioi x) x := by
  have he : HasDerivAt (fun t => exp (D.r * t)) (exp (D.r * x) * (D.r * 1)) x :=
    ((hasDerivAt_id x).const_mul D.r).exp
  have h := he.hasDerivWithinAt.mul (D.KK_right hx)
  refine h.congr_deriv ?_
  unfold ll; ring

lemma eK_cont : Continuous (fun t => exp (D.r * t) * D.KK t) := by
  have := D.KK_cont; fun_prop

lemma kk_integrableOn (t : ℝ) : IntegrableOn D.kk (Ioc 0 t) :=
  intervalIntegral.integrableOn_deriv_right_of_nonneg D.KK_cont.continuousOn
    (fun x hx => D.KK_right hx.1) (fun x _ => D.kk_nonneg x)

lemma ll_integrableOn (t : ℝ) : IntegrableOn D.ll (Ioc 0 t) :=
  intervalIntegral.integrableOn_deriv_right_of_nonneg D.eK_cont.continuousOn
    (fun x hx => D.eK_right hx.1) (fun x _ => D.ll_nonneg x)

lemma kk_ii {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable D.kk volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (D.kk_integrableOn t)

lemma ll_ii {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable D.ll volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (D.ll_integrableOn t)

lemma int_kk {t : ℝ} (ht : 0 ≤ t) : ∫ x in (0 : ℝ)..t, D.kk x = D.KK t - D.KK 0 :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht D.KK_cont.continuousOn
    (fun x hx => D.KK_right hx.1) (D.kk_ii ht)

lemma int_ll {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, D.ll x = exp (D.r * t) * D.KK t - D.KK 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht D.eK_cont.continuousOn
    (fun x hx => D.eK_right hx.1) (D.ll_ii ht)]
  simp

lemma int_kk_rKK {t : ℝ} (ht : 0 ≤ t) (m : ℝ) :
    ∫ x in (0 : ℝ)..t, (D.kk x + D.r * D.KK x) * m =
      m * (D.KK t - D.KK 0 + D.r * ∫ x in (0 : ℝ)..t, D.KK x) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (D.kk_ii ht)
    ((D.KK_cont.intervalIntegrable 0 t).const_mul D.r), intervalIntegral.integral_const_mul,
    D.int_kk ht]
  ring

noncomputable abbrev C : ContModel := model D.Tbar D.r D.θl D.dens
noncomputable abbrev g : Measure (ℝ × ℝ) := tailCensor D.dens D.α D.β D.T

noncomputable def Λa : Measure ℝ := ENNReal.ofReal (D.KK 0) • Measure.dirac (0 : ℝ)
noncomputable def Λc : Measure ℝ :=
  (volume.restrict (Ioo 0 D.Tbar)).withDensity (fun x => ENNReal.ofReal (D.ll x))
noncomputable def Λ : Measure ℝ := D.Λa + D.Λc
noncomputable def s (τ : ℝ) : ℝ := if τ = 0 then D.c0 else exp (-(D.r * τ))

lemma kk_meas : Measurable D.kk := by
  have ha : Continuous (fun t => D.α (clamp D.T t)) :=
    D.hαc.comp_continuous (continuous_clamp D.T) (clamp_mem D.hT.le)
  have hb : Continuous (fun t => D.β (clamp D.T t)) :=
    D.hβc.comp_continuous (continuous_clamp D.T) (clamp_mem D.hT.le)
  have ha' := ha.measurable; have hb' := hb.measurable; have hbb' := D.bb_cont.measurable
  unfold kk betaRHS
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  exact (measurable_const.mul ((((hb'.sub ha').div (measurable_const.sub ha')).mul
    measurable_const).mul hb')).div (measurable_const.mul (hbb'.pow_const 2))

lemma ll_meas : Measurable D.ll := by
  unfold ll
  exact (continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
    (D.kk_meas.add (measurable_const.mul D.KK_cont.measurable))

lemma Λa_fin : IsFiniteMeasure D.Λa := ⟨by simp [Λa]⟩

lemma Λc_fin : IsFiniteMeasure D.Λc := by
  unfold Λc
  apply isFiniteMeasure_withDensity_ofReal
  exact ((D.ll_integrableOn D.Tbar).mono_set Ioo_subset_Ioc_self).hasFiniteIntegral

lemma Λ_fin : IsFiniteMeasure D.Λ := by
  haveI := D.Λa_fin; haveI := D.Λc_fin; unfold Λ; infer_instance

lemma Λ_compl : D.Λ (Ico 0 D.Tbar)ᶜ = 0 := by
  have hTb : 0 < D.Tbar := lt_of_lt_of_le D.hT D.hTbar
  unfold Λ; rw [Measure.add_apply]
  have h1 : D.Λa (Ico 0 D.Tbar)ᶜ = 0 := by
    unfold Λa; rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ico.compl]
    simp [hTb]
  have h2 : D.Λc (Ico 0 D.Tbar)ᶜ = 0 := by
    unfold Λc
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply measurableSet_Ico.compl]
    have : (Ico 0 D.Tbar)ᶜ ∩ Ioo 0 D.Tbar = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_Ico, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; exact h1 ⟨h2.1.le, h2.2⟩
    rw [this, measure_empty]
  rw [h1, h2, add_zero]

lemma ae_mem : ∀ᵐ t ∂D.Λ, t ∈ Ico 0 D.Tbar := ae_iff.2 D.Λ_compl

lemma Λ_Iio0 : D.Λ (Iio 0) = 0 :=
  measure_mono_null (fun x hx => fun h => absurd h.1 (not_le.2 hx)) D.Λ_compl

lemma integrable_bdd {f : ℝ → ℝ} (hf : Measurable f) (Cb : ℝ)
    (hC : ∀ t ∈ Ico 0 D.Tbar, |f t| ≤ Cb) : Integrable f D.Λ := by
  haveI := D.Λ_fin
  refine (integrable_const Cb).mono' hf.aestronglyMeasurable ?_
  filter_upwards [D.ae_mem] with t ht
  rw [Real.norm_eq_abs]; exact hC t ht

lemma setInt {f : ℝ → ℝ} (hf : Integrable f D.Λ) {t : ℝ} (ht : 0 < t) (htT : t ≤ D.Tbar) :
    ∫ x in Iio t, f x ∂D.Λ = D.KK 0 * f 0 + ∫ x in (0 : ℝ)..t, D.ll x * f x := by
  have hr : D.Λ.restrict (Iio t) = D.Λa.restrict (Iio t) + D.Λc.restrict (Iio t) := by
    unfold Λ; exact Measure.restrict_add _ _ _
  have hf' := hf.restrict (s := Iio t)
  rw [hr] at hf'
  rw [hr, integral_add_measure hf'.left_of_add_measure hf'.right_of_add_measure]
  have ha : D.Λa.restrict (Iio t) = ENNReal.ofReal (D.KK 0) • Measure.dirac 0 := by
    unfold Λa
    rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem]
    exact (ae_dirac_iff (p := fun x => x ∈ Iio t) measurableSet_Iio).2 ht
  have hc : D.Λc.restrict (Iio t) =
      (volume.restrict (Ioo 0 t)).withDensity (fun x => ENNReal.ofReal (D.ll x)) := by
    unfold Λc
    rw [restrict_withDensity measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    congr 2
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 htT⟩
  rw [ha, hc, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (D.KK_nonneg 0),
    integral_withDensity_eq_integral_toReal_smul D.ll_meas.ennreal_ofReal
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo (fun x _ => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (D.ll_nonneg x)]

lemma cdf_pos {t : ℝ} (ht : 0 < t) (htT : t ≤ D.Tbar) : cdf D.Λ t = exp (D.r * t) * D.KK t := by
  haveI := D.Λ_fin
  have h1 := D.setInt (f := fun _ => (1 : ℝ)) (integrable_const 1) ht htT
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  unfold cdf; rw [h1]; simp only [mul_one]; rw [D.int_ll ht.le]; ring

lemma cdf_zero : cdf D.Λ 0 = 0 := by
  unfold cdf; rw [measureReal_def, D.Λ_Iio0, ENNReal.toReal_zero]

lemma c0_bounds : 0 ≤ D.c0 ∧ D.c0 ≤ 1 := by
  unfold c0; split_ifs <;> norm_num

lemma exp_le (τ : ℝ) (hτ : 0 ≤ τ) : exp (-(D.r * τ)) ≤ 1 :=
  exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg D.hr.le hτ))

lemma s_bounds (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ D.s τ ∧ D.s τ ≤ 1 := by
  unfold s; split_ifs
  · exact D.c0_bounds
  · exact ⟨(exp_pos _).le, D.exp_le τ hτ⟩

lemma s_meas : Measurable D.s := by
  unfold s
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable

noncomputable def fm (m τ : ℝ) : ℝ :=
  exp (-(D.r * τ)) * max (D.bb τ) (1 / 2) + D.s τ * (m - D.bb τ)

lemma fm_int (m : ℝ) : Integrable (D.fm m) D.Λ := by
  refine D.integrable_bdd (Cb := 1 + (|m| + 1)) ?_ ?_
  · unfold fm
    exact ((continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      (D.bb_cont.max continuous_const)).measurable.add
      (D.s_meas.mul (measurable_const.sub D.bb_cont.measurable))
  · intro τ hτ
    have hb := D.bb_bounds τ
    have he := D.exp_le τ hτ.1
    have hs := D.s_bounds τ hτ.1
    unfold fm
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [max_eq_left hb.1, abs_of_nonneg (mul_nonneg (exp_pos _).le (by linarith))]
      nlinarith [exp_pos (-(D.r * τ))]
    · rw [abs_mul, abs_of_nonneg hs.1]
      have : |m - D.bb τ| ≤ |m| + 1 := by
        refine (abs_sub _ _).trans ?_; rw [abs_of_pos (D.bb_pos τ)]; linarith
      nlinarith [abs_nonneg (m - D.bb τ)]

lemma fm_zero (m : ℝ) : D.fm m 0 = D.kap m := by
  unfold fm s kap
  rw [if_pos rfl, D.bb_zero, mul_zero, neg_zero, exp_zero, one_mul]
  have := (D.bb_bounds 0).1; rw [D.bb_zero] at this
  rw [max_eq_left this]

lemma fm_pos (m : ℝ) {τ : ℝ} (hτ : 0 < τ) : D.fm m τ = exp (-(D.r * τ)) * m := by
  unfold fm s
  rw [if_neg hτ.ne', max_eq_left (D.bb_bounds τ).1]; ring

lemma int_fm (m : ℝ) {t : ℝ} (ht : 0 < t) (htT : t ≤ D.Tbar) :
    ∫ τ in Iio t, D.fm m τ ∂D.Λ =
      D.KK 0 * D.kap m + m * (D.KK t - D.KK 0 + D.r * ∫ x in (0 : ℝ)..t, D.KK x) := by
  rw [D.setInt (D.fm_int m) ht htT, D.fm_zero, ← D.int_kk_rKK ht.le m]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [uIoc_of_le ht.le] at hx
  rw [D.fm_pos m hx.1]; unfold ll
  have : exp (D.r * x) * exp (-(D.r * x)) = 1 := by rw [← exp_add]; simp
  linear_combination ((D.kk x + D.r * D.KK x) * m) * this

lemma ellC_pos (m : ℝ) {t : ℝ} (ht : 0 < t) (htT : t ≤ D.Tbar) :
    D.C.ellC D.Λ D.Gam D.bb D.s m t = D.GG m t - D.Gam m := by
  have hI := D.int_fm m ht htT
  unfold fm at hI
  simp only [ContModel.ellC, C, model]
  rw [D.cdf_pos ht htT, hI]
  unfold GG
  have he : exp (D.r * t) * exp (-(D.r * t)) = 1 := by rw [← exp_add]; simp
  linear_combination (D.KK t * max m (1 / 2)) * he

lemma ellC_zero (m : ℝ) : D.C.ellC D.Λ D.Gam D.bb D.s m 0 = - D.Gam m := by
  simp only [ContModel.ellC, C, model]
  rw [D.cdf_zero, setIntegral_measure_zero _ D.Λ_Iio0]; ring

lemma GG_cont (m : ℝ) : Continuous (fun t => D.GG m t) := by
  have hI : Continuous fun t => ∫ x in (0 : ℝ)..t, D.KK x :=
    intervalIntegral.continuous_primitive (fun a b => D.KK_cont.intervalIntegrable a b) 0
  unfold GG
  exact (((continuous_const.mul continuous_id).add (D.KK_cont.mul continuous_const)).add
    continuous_const).sub (continuous_const.mul hI)

lemma GG_bdd (m : ℝ) : BddAbove ((fun t => D.GG m t) '' Icc 0 D.T) :=
  (isCompact_Icc.image (D.GG_cont m)).bddAbove

lemma GG_le_Gam (m : ℝ) {t : ℝ} (ht : t ∈ Icc 0 D.T) : D.GG m t ≤ D.Gam m :=
  le_csSup (D.GG_bdd m) (mem_image_of_mem _ ht)

lemma Gam_eq (m t0 : ℝ) (ht0 : t0 ∈ Icc 0 D.T) (h : ∀ s ∈ Icc 0 D.T, D.GG m s ≤ D.GG m t0) :
    D.Gam m = D.GG m t0 :=
  IsGreatest.csSup_eq ⟨mem_image_of_mem _ ht0, by rintro _ ⟨s, hs, rfl⟩; exact h s hs⟩

lemma GG_convex (t : ℝ) {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    D.GG (a * x + b * y) t ≤ a * D.GG x t + b * D.GG y t := by
  have key : max (a * x + b * y) (1 / 2) ≤ a * max x (1 / 2) + b * max y (1 / 2) := by
    apply max_le
    · nlinarith [le_max_left x (1 / 2), le_max_left y (1 / 2)]
    · nlinarith [le_max_right x (1 / 2), le_max_right y (1 / 2)]
  have hK := D.KK_nonneg t
  obtain rfl : b = 1 - a := by linarith
  have e : a * D.GG x t + (1 - a) * D.GG y t - D.GG (a * x + (1 - a) * y) t =
      D.KK t * (a * max x (1 / 2) + (1 - a) * max y (1 / 2) - max (a * x + (1 - a) * y) (1 / 2)) := by
    unfold GG kap; ring
  nlinarith [mul_nonneg hK (sub_nonneg.2 key)]

lemma Gam_convex : ConvexOn ℝ univ D.Gam := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  apply csSup_le ((nonempty_Icc.2 D.hT.le).image _)
  rintro _ ⟨t, ht, rfl⟩
  calc D.GG (a * x + b * y) t ≤ a * D.GG x t + b * D.GG y t := D.GG_convex t ha hb hab
    _ ≤ a * D.Gam x + b * D.Gam y :=
      add_le_add (mul_le_mul_of_nonneg_left (D.GG_le_Gam x ht) ha)
        (mul_le_mul_of_nonneg_left (D.GG_le_Gam y ht) hb)

lemma Gam_cont : Continuous D.Gam :=
  continuousOn_univ.1 (D.Gam_convex.continuousOn isOpen_univ)

lemma GG_hasDerivAt (m : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 D.T) :
    HasDerivAt (fun u => D.GG m u) (D.DD m t) t := by
  have hI := (D.KK_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h := ((((hasDerivAt_id' t).const_mul (m - D.θl)).add
    ((D.KK_hasDerivAt ht).mul_const (max m (1 / 2) - m))).add_const
      (D.KK 0 * (m - D.kap m))).sub (hI.const_mul (m * D.r))
  unfold GG DD
  refine h.congr_deriv ?_
  ring

lemma Dform_nonpos (θ r a b m : ℝ) (hθ : 0 ≤ θ) (hr : 0 < r) (hb : 1 / 2 ≤ b) (ha : a < 1 / 2)
    (h1 : 1 / 2 ≤ m → m ≤ b) (h2 : m < 1 / 2 → a ≤ m) :
    (m - θ) + θ * ((b - a) / (1 / 2 - a) * r * b) / (r * b ^ 2) * (max m (1 / 2) - m) -
      m * r * ((b - θ) / (r * b)) ≤ 0 := by
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  have hbp : 0 < b := by linarith
  have ha0 : (1 / 2 - a) ≠ 0 := by intro h; linarith
  have hap : 0 < 1 / 2 - a := by linarith
  have ha2 : 1 - a * 2 ≠ 0 := by intro h; linarith
  have ha2' : 1 - 2 * a ≠ 0 := by intro h; linarith
  have hr0 : r ≠ 0 := hr.ne'
  rcases le_or_gt (1 / 2) m with hm | hm
  · rw [max_eq_left hm]
    have e : (m - θ) + θ * ((b - a) / (1 / 2 - a) * r * b) / (r * b ^ 2) * (m - m) -
        m * r * ((b - θ) / (r * b)) = θ * (m - b) / b := by field_simp; ring
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [h1 hm]) hbp.le
  · rw [max_eq_right hm.le]
    have e : (m - θ) + θ * ((b - a) / (1 / 2 - a) * r * b) / (r * b ^ 2) * (1 / 2 - m) -
        m * r * ((b - θ) / (r * b)) = θ * ((m - a) * (1 / 2 - b)) / ((1 / 2 - a) * b) := by
      field_simp; ring
    rw [e]
    have := h2 hm
    exact div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [mul_nonneg hθ (mul_nonneg (sub_nonneg.2 this) (by linarith : (0:ℝ) ≤ b - 1 / 2))])
      (mul_pos hap hbp).le

lemma Dform_nonneg (θ r a b m : ℝ) (hθ : 0 ≤ θ) (hr : 0 < r) (hb : 1 / 2 ≤ b) (ha : a < 1 / 2)
    (h1 : 1 / 2 ≤ m → b ≤ m) (h2 : m < 1 / 2 → m ≤ a) :
    0 ≤ (m - θ) + θ * ((b - a) / (1 / 2 - a) * r * b) / (r * b ^ 2) * (max m (1 / 2) - m) -
      m * r * ((b - θ) / (r * b)) := by
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  have hbp : 0 < b := by linarith
  have ha0 : (1 / 2 - a) ≠ 0 := by intro h; linarith
  have hap : 0 < 1 / 2 - a := by linarith
  have ha2 : 1 - a * 2 ≠ 0 := by intro h; linarith
  have ha2' : 1 - 2 * a ≠ 0 := by intro h; linarith
  have hr0 : r ≠ 0 := hr.ne'
  rcases le_or_gt (1 / 2) m with hm | hm
  · rw [max_eq_left hm]
    have e : (m - θ) + θ * ((b - a) / (1 / 2 - a) * r * b) / (r * b ^ 2) * (m - m) -
        m * r * ((b - θ) / (r * b)) = θ * (m - b) / b := by field_simp; ring
    rw [e]
    exact div_nonneg (by nlinarith [h1 hm]) hbp.le
  · rw [max_eq_right hm.le]
    have e : (m - θ) + θ * ((b - a) / (1 / 2 - a) * r * b) / (r * b ^ 2) * (1 / 2 - m) -
        m * r * ((b - θ) / (r * b)) = θ * ((a - m) * (b - 1 / 2)) / ((1 / 2 - a) * b) := by
      field_simp; ring
    rw [e]
    have := h2 hm
    exact div_nonneg
      (mul_nonneg hθ (mul_nonneg (sub_nonneg.2 this) (by linarith)))
      (mul_pos hap hbp).le

lemma DD_eq {t : ℝ} (ht : t ∈ Ioo 0 D.T) (m : ℝ) :
    D.DD m t = (m - D.θl) + D.θl * ((D.β t - D.α t) / (1 / 2 - D.α t) * D.r * D.β t) /
      (D.r * D.β t ^ 2) * (max m (1 / 2) - m) - m * D.r * ((D.β t - D.θl) / (D.r * D.β t)) := by
  have hm : t ∈ Icc 0 D.T := Ioo_subset_Icc_self ht
  have hbb : D.bb t = D.β t := D.bb_of_mem hm
  unfold DD kk KK
  rw [if_pos ht, clamp_of_mem hm, hbb]
  rfl

lemma DD_nonpos (m : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 D.T) (h1 : 1 / 2 ≤ m → m ≤ D.β t)
    (h2 : m < 1 / 2 → D.α t ≤ m) : D.DD m t ≤ 0 := by
  rw [D.DD_eq ht]
  exact Dform_nonpos _ _ _ _ _ D.hθ0 D.hr (D.hab t (Ioo_subset_Icc_self ht)).2 (D.hode t ht).1 h1 h2

lemma DD_nonneg (m : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 D.T) (h1 : 1 / 2 ≤ m → D.β t ≤ m)
    (h2 : m < 1 / 2 → m ≤ D.α t) : 0 ≤ D.DD m t := by
  rw [D.DD_eq ht]
  exact Dform_nonneg _ _ _ _ _ D.hθ0 D.hr (D.hab t (Ioo_subset_Icc_self ht)).2 (D.hode t ht).1 h1 h2

lemma GG_max (m t0 : ℝ) (ht0 : t0 ∈ Icc 0 D.T) (hup : ∀ s ∈ Ioo 0 t0, 0 ≤ D.DD m s)
    (hdn : ∀ s ∈ Ioo t0 D.T, D.DD m s ≤ 0) : ∀ s ∈ Icc 0 D.T, D.GG m s ≤ D.GG m t0 := by
  intro s hs
  rcases le_total s t0 with h | h
  · have hmono : MonotoneOn (fun u => D.GG m u) (Icc 0 t0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => D.DD m u) (convex_Icc 0 t0)
        (D.GG_cont m).continuousOn
      · intro x hx; rw [interior_Icc] at hx
        exact (D.GG_hasDerivAt m ⟨hx.1, lt_of_lt_of_le hx.2 ht0.2⟩).hasDerivWithinAt
      · intro x hx; rw [interior_Icc] at hx; exact hup x hx
    exact hmono ⟨hs.1, h⟩ ⟨ht0.1, le_rfl⟩ h
  · have hanti : AntitoneOn (fun u => D.GG m u) (Icc t0 D.T) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => D.DD m u) (convex_Icc t0 D.T)
        (D.GG_cont m).continuousOn
      · intro x hx; rw [interior_Icc] at hx
        exact (D.GG_hasDerivAt m ⟨lt_of_le_of_lt ht0.1 hx.1, hx.2⟩).hasDerivWithinAt
      · intro x hx; rw [interior_Icc] at hx; exact hdn x hx
    exact hanti ⟨le_rfl, ht0.2⟩ ⟨h, hs.2⟩ h

lemma GG_after (m : ℝ) {t : ℝ} (h : D.T ≤ t) :
    D.GG m t = D.GG m D.T + D.θl * (m - 1) * (t - D.T) := by
  have hI : ∫ x in (0 : ℝ)..t, D.KK x =
      (∫ x in (0 : ℝ)..D.T, D.KK x) + (t - D.T) * ((1 - D.θl) / D.r) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (D.KK_cont.intervalIntegrable 0 D.T)
      (D.KK_cont.intervalIntegrable D.T t)]
    congr 1
    rw [intervalIntegral.integral_congr (g := fun _ => (1 - D.θl) / D.r)
      (fun x hx => D.KK_of_ge (by rw [uIcc_of_le h] at hx; exact hx.1))]
    simp; ring
  have hr0 : D.r ≠ 0 := D.hr.ne'
  unfold GG; rw [hI, D.KK_of_ge h, D.KK_of_ge le_rfl]
  field_simp; ring

lemma GG_le_Gam_all (m : ℝ) (hm : m ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 D.Tbar) :
    D.GG m t ≤ D.Gam m := by
  by_cases h : t ≤ D.T
  · exact D.GG_le_Gam m ⟨ht.1, h⟩
  · push Not at h
    rw [D.GG_after m h.le]
    have := D.GG_le_Gam m ⟨D.hT.le, le_rfl⟩
    nlinarith [mul_nonneg D.hθ0 (sub_nonneg.2 hm), sub_nonneg.2 h.le]

lemma GG_zero (m : ℝ) : D.GG m 0 = D.KK 0 * (max m (1 / 2) - D.kap m) := by
  unfold GG; rw [intervalIntegral.integral_same]; ring

lemma kap_le (m : ℝ) : D.kap m ≤ max m (1 / 2) := by
  unfold kap c0; split_ifs with h
  · rw [h]; linarith [le_max_right m (1 / 2)]
  · linarith [le_max_left m (1 / 2)]

lemma GG0_nonneg (m : ℝ) : 0 ≤ D.GG m 0 := by
  rw [D.GG_zero]; exact mul_nonneg (D.KK_nonneg 0) (sub_nonneg.2 (D.kap_le m))

lemma GG0_zero (hcase : D.β0 = D.θl ∨ D.α 0 = 1 / 2 ∨ D.β0 = 1 / 2) {m : ℝ}
    (hm : m ∈ Icc (D.α 0) D.β0) : D.GG m 0 = 0 := by
  rw [D.GG_zero]
  rcases hcase with h | h | h
  · rw [D.KK_zero, h, sub_self, zero_div, zero_mul]
  · have h12 : 1 / 2 ≤ m := h ▸ hm.1
    unfold kap c0; split_ifs with hc
    · rw [max_eq_right (hm.2.trans hc.le), hc]; ring
    · rw [max_eq_left h12]; ring
  · unfold kap c0; rw [if_pos h, max_eq_right (hm.2.trans h.le), h]; ring

lemma support_ellC (hcase : D.β0 = D.θl ∨ D.α 0 = 1 / 2 ∨ D.β0 = 1 / 2) {p : ℝ × ℝ}
    (hp : (p.2 = 0 ∧ D.α 0 ≤ p.1 ∧ p.1 ≤ D.β 0) ∨
      (p.2 ∈ Icc 0 D.T ∧ (p.1 = D.α p.2 ∨ p.1 = D.β p.2))) :
    D.C.ellC D.Λ D.Gam D.bb D.s p.1 p.2 = 0 := by
  have h0T : (0 : ℝ) ∈ Icc 0 D.T := ⟨le_rfl, D.hT.le⟩
  have caseA : ∀ m, m ∈ Icc (D.α 0) D.β0 → D.C.ellC D.Λ D.Gam D.bb D.s m 0 = 0 := by
    intro m hm
    rw [D.ellC_zero]
    have hG : D.Gam m = D.GG m 0 := by
      refine D.Gam_eq m 0 h0T (D.GG_max m 0 h0T ?_ ?_)
      · intro s hs; exact absurd (hs.1.trans hs.2) (lt_irrefl 0)
      · intro s hs
        have hsI : s ∈ Icc 0 D.T := Ioo_subset_Icc_self hs
        refine D.DD_nonpos m hs (fun _ => ?_) (fun _ => ?_)
        · exact hm.2.trans (D.hβ00 ▸ D.hβm h0T hsI hs.1.le)
        · exact (D.hαa h0T hsI hs.1.le).trans hm.1
    rw [hG, D.GG0_zero hcase hm, neg_zero]
  rcases hp with ⟨h0, h1, h2⟩ | ⟨ht, hm⟩
  · rw [h0]; exact caseA p.1 ⟨h1, D.hβ00 ▸ h2⟩
  · rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0] at hm ⊢
      have hα := (D.hab 0 h0T).1; have hβ := (D.hab 0 h0T).2
      rcases hm with h | h
      · exact caseA p.1 ⟨h.ge, by rw [h, ← D.hβ00]; linarith⟩
      · exact caseA p.1 ⟨by rw [h]; linarith, by rw [h, D.hβ00]⟩
    · rw [D.ellC_pos p.1 hpos (ht.2.trans D.hTbar), sub_eq_zero]
      have hb12 : ∀ s ∈ Icc 0 D.T, 1 / 2 ≤ D.β s := fun s hs => (D.hab s hs).2
      have hαlt : D.α p.2 < 1 / 2 := by
        rcases eq_or_lt_of_le ht.2 with hT | hT
        · rw [hT, D.hαT]; norm_num
        · exact (D.hode p.2 ⟨hpos, hT⟩).1
      symm
      refine D.Gam_eq p.1 p.2 ht (D.GG_max p.1 p.2 ht ?_ ?_)
      · intro s hs
        have hsI : s ∈ Icc 0 D.T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rcases hm with h | h
        · refine D.DD_nonneg p.1 ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ (fun h' => ?_) (fun _ => ?_)
          · exact absurd (h ▸ h') (not_le.2 hαlt)
          · rw [h]; exact D.hαa hsI ht hs.2.le
        · refine D.DD_nonneg p.1 ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ (fun _ => ?_) (fun h' => ?_)
          · rw [h]; exact D.hβm hsI ht hs.2.le
          · exact absurd (h ▸ h') (not_lt.2 (hb12 p.2 ht))
      · intro s hs
        have hsI : s ∈ Icc 0 D.T := ⟨ht.1.trans hs.1.le, hs.2.le⟩
        rcases hm with h | h
        · refine D.DD_nonpos p.1 ⟨hpos.trans hs.1, hs.2⟩ (fun h' => ?_) (fun _ => ?_)
          · exact absurd (h ▸ h') (not_le.2 hαlt)
          · rw [h]; exact D.hαa ht hsI hs.1.le
        · refine D.DD_nonpos p.1 ⟨hpos.trans hs.1, hs.2⟩ (fun _ => ?_) (fun h' => ?_)
          · rw [h]; exact D.hβm ht hsI hs.1.le
          · exact absurd (h ▸ h') (not_lt.2 (hb12 p.2 ht))

lemma selection
    (hcont : ∀ t, 0 ≤ t → t < D.T →
      D.g.real {p : ℝ × ℝ | t < p.2} = cdfOf D.dens (D.α t) + 1 - cdfOf D.dens (D.β t) ∧
        0 < cdfOf D.dens (D.α t) + 1 - cdfOf D.dens (D.β t) ∧
        ∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂D.g =
          (cdfOf D.dens (D.α t) + 1 - cdfOf D.dens (D.β t)) * D.β t)
    (hafter : ∀ t, D.T ≤ t → D.g.real {p : ℝ × ℝ | t < p.2} = 0) :
    D.C.IsSelectionC D.g D.Λ D.bb D.s := by
  refine ⟨fun τ hτ => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have := D.bb_bounds τ; exact ⟨by linarith, this.2.1⟩
  · intro hpos
    have hτ0 : 0 ≤ τ := hτ.1
    rcases lt_or_ge τ D.T with h | h
    · obtain ⟨e1, e2, e3⟩ := hcont τ hτ0 h
      rw [e3, e1, mul_div_cancel_left₀ _ e2.ne', D.bb_of_mem ⟨hτ0, h.le⟩]
    · rw [hafter τ h] at hpos; exact absurd hpos (lt_irrefl 0)
  · intro m _
    show exp (-(D.r * τ)) * max (D.bb τ) (1 / 2) + D.s τ * (m - D.bb τ) ≤
      exp (-(D.r * τ)) * max m (1 / 2)
    have hb := D.bb_bounds τ
    rw [max_eq_left hb.1]
    unfold s
    split_ifs with h0
    · subst h0
      simp only [mul_zero, neg_zero, exp_zero, one_mul]
      rw [D.bb_zero]
      unfold c0; split_ifs with hc
      · rw [hc]; linarith [le_max_right m (1 / 2)]
      · linarith [le_max_left m (1 / 2)]
    · have he := exp_pos (-(D.r * τ))
      nlinarith [le_max_left m (1 / 2)]
  · refine D.integrable_bdd (Cb := 1) ?_ ?_
    · exact ((continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (D.bb_cont.max continuous_const)).measurable
    · intro τ hτ
      have hb := D.bb_bounds τ
      have he := D.exp_le τ hτ.1
      show |exp (-(D.r * τ)) * max (D.bb τ) (1 / 2)| ≤ 1
      rw [max_eq_left hb.1, abs_of_nonneg (mul_nonneg (exp_pos _).le (by linarith))]
      nlinarith [exp_pos (-(D.r * τ))]
  · refine D.integrable_bdd (Cb := 1) D.s_meas ?_
    intro τ hτ
    have hs := D.s_bounds τ hτ.1
    rw [abs_of_nonneg hs.1]; exact hs.2
  · refine D.integrable_bdd (Cb := 1) (D.s_meas.mul D.bb_cont.measurable) ?_
    intro τ hτ
    have hs := D.s_bounds τ hτ.1
    have hb := D.bb_bounds τ
    rw [abs_of_nonneg (mul_nonneg hs.1 (by linarith))]
    nlinarith

lemma compl_slack
    (hmps : ∀ m, D.C.mpsSlack D.g m = 0) (hslack : ∀ t, 0 ≤ t → D.C.slack D.g t = 0)
    (ν : Measure ℝ) : D.C.ComplSlackC D.g D.Λ ν := by
  have hs0 : D.C.slack D.g =ᵐ[D.Λ] 0 := by
    filter_upwards [D.ae_mem] with t ht; exact hslack t ht.1
  have hm0 : D.C.mpsSlack D.g = 0 := funext hmps
  refine ⟨(integrable_zero ℝ ℝ D.Λ).congr hs0.symm, by rw [hm0]; exact integrable_zero ℝ ℝ ν, ?_⟩
  unfold ContModel.lagrangianC
  rw [integral_congr_ae hs0, hm0]; simp

lemma rd_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) : Monotone (fun z => derivWithin f (Ioi z) z) := by
  have := hf.monotoneOn_rightDeriv; rwa [interior_univ, monotoneOn_univ] at this

lemma rd_rc {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (x : ℝ) :
    ContinuousWithinAt (fun z => derivWithin f (Ioi z) z) (Ici x) x := by
  have hfc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hmono := rd_mono hf
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact lt_of_lt_of_le ha (hmono hz)
  · intro c hc
    have hd := hf.hasDerivWithinAt_rightDeriv_of_mem_interior (x := x) (by simp)
    rw [hasDerivWithinAt_iff_tendsto_slope, diff_singleton_eq_self (show x ∉ Ioi x from lt_irrefl x)] at hd
    have hev : ∀ᶠ y in 𝓝[Ioi x] x, slope f x y < c := hd (Iio_mem_nhds hc)
    obtain ⟨y, hy1, hy2⟩ := (hev.and self_mem_nhdsWithin).exists
    have hxy : x < y := hy2
    have hcont : ContinuousAt (fun z => slope f z y) x := by
      simp only [slope_def_field]
      exact (continuousAt_const.sub hfc.continuousAt).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.2 hxy.ne')
    have h1 : ∀ᶠ z in 𝓝 x, slope f z y ∈ Iio c := hcont.eventually (Iio_mem_nhds hy1)
    have h2 : ∀ᶠ z in 𝓝 x, z < y := Iio_mem_nhds hxy
    filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with z hz
    exact lt_of_le_of_lt (hf.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ y) hz.2) hz.1

noncomputable def Fst : StieltjesFunction ℝ :=
  ⟨fun z => derivWithin D.Gam (Ioi z) z, rd_mono D.Gam_convex, rd_rc D.Gam_convex⟩

noncomputable def ν : Measure ℝ := D.Fst.measure.restrict (Ioo 0 1)

lemma ν_second : ContModel.IsSecondDerivMeasure D.Gam D.ν := by
  refine ⟨?_, fun a b ha hab hb => ?_⟩
  · unfold ν; rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  · unfold ν
    rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.2 (show Ioc a b ⊆ Ioo 0 1 from
        fun x hx => ⟨ha.trans hx.1, lt_of_le_of_lt hx.2 hb⟩),
      StieltjesFunction.measure_Ioc]
    rfl

theorem main (hcase : D.β0 = D.θl ∨ D.α 0 = 1 / 2 ∨ D.β0 = 1 / 2)
    (hmps : ∀ m, D.C.mpsSlack D.g m = 0) (hslack : ∀ t, 0 ≤ t → D.C.slack D.g t = 0)
    (hcont : ∀ t, 0 ≤ t → t < D.T →
      D.g.real {p : ℝ × ℝ | t < p.2} = cdfOf D.dens (D.α t) + 1 - cdfOf D.dens (D.β t) ∧
        0 < cdfOf D.dens (D.α t) + 1 - cdfOf D.dens (D.β t) ∧
        ∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂D.g =
          (cdfOf D.dens (D.α t) + 1 - cdfOf D.dens (D.β t)) * D.β t)
    (hafter : ∀ t, D.T ≤ t → D.g.real {p : ℝ × ℝ | t < p.2} = 0)
    (hsupp : ∀ p, InSupport D.g p →
      (p.2 = 0 ∧ D.α 0 ≤ p.1 ∧ p.1 ≤ D.β 0) ∨
        (p.2 ∈ Icc 0 D.T ∧ (p.1 = D.α p.2 ∨ p.1 = D.β p.2))) :
    ∃ (Λ ν : Measure ℝ) (Γ mhat s : ℝ → ℝ),
      D.C.IsMultiplier Λ ∧ ConvexOn ℝ (Icc 0 1) Γ ∧
      ContinuousOn Γ (Icc 0 1) ∧ ContModel.IsSecondDerivMeasure Γ ν ∧
      D.C.IsSelectionC D.g Λ mhat s ∧
      D.C.FOCC D.g Λ Γ mhat s ∧
      D.C.ComplSlackC D.g Λ ν := by
  refine ⟨D.Λ, D.ν, D.Gam, D.bb, D.s, ⟨D.Λ_fin, D.Λ_compl⟩,
    D.Gam_convex.subset (subset_univ _) (convex_Icc 0 1), D.Gam_cont.continuousOn, D.ν_second,
    D.selection hcont hafter, ⟨?_, fun p hp => D.support_ellC hcase (hsupp p hp)⟩,
    D.compl_slack hmps hslack D.ν⟩
  intro p hp
  have hm : p.1 ∈ Icc (0 : ℝ) 1 := hp.1
  have ht : p.2 ∈ Icc 0 D.Tbar := hp.2
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, D.ellC_zero]
    have := D.GG_le_Gam p.1 ⟨le_rfl, D.hT.le⟩
    have := D.GG0_nonneg p.1
    linarith
  · rw [D.ellC_pos p.1 h ht.2]
    linarith [D.GG_le_Gam_all p.1 hm.2 ⟨h.le, ht.2⟩]

end Dat
end TCM

open PersuasionStopping PersuasionStopping.CentralBank in
theorem solution (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r)
    (hθ : θlow ∈ Ico (0 : ℝ) 1) (hdens : IsRegularDensity dens) (Tstar β0 : ℝ) (hT : 0 < Tstar)
    (α β : ℝ → ℝ) (hsol : IsODE2Solution dens r Tstar β0 α β) (hβ0 : θlow ≤ β0)
    (hcase : β0 = θlow ∨ α 0 = 1 / 2 ∨ β0 = 1 / 2) (Tbar : ℝ) (hTbar : Tstar ≤ Tbar) :
    ∃ (Λ ν : Measure ℝ) (Γ mhat s : ℝ → ℝ),
      (model Tbar r θlow dens).IsMultiplier Λ ∧ ConvexOn ℝ (Icc 0 1) Γ ∧
      ContinuousOn Γ (Icc 0 1) ∧ ContModel.IsSecondDerivMeasure Γ ν ∧
      (model Tbar r θlow dens).IsSelectionC (tailCensor dens α β Tstar) Λ mhat s ∧
      (model Tbar r θlow dens).FOCC (tailCensor dens α β Tstar) Λ Γ mhat s ∧
      (model Tbar r θlow dens).ComplSlackC (tailCensor dens α β Tstar) Λ ν := by
  obtain ⟨-, -, hmps, hslack, hcont, hafter, hsupp⟩ :=
    tailCensor_props r θlow dens hr hθ hdens Tstar β0 hT α β hsol Tbar hTbar
  obtain ⟨hαc, hβc, hαa, hβm, hab, hode, hαT, hβT, hβ00⟩ := hsol
  exact TCM.Dat.main
    { r := r, θl := θlow, dens := dens, T := Tstar, β0 := β0, α := α, β := β, Tbar := Tbar,
      hr := hr, hθ0 := hθ.1, hθ1 := hθ.2, hT := hT, hTbar := hTbar, hβ0 := hβ0,
      hαc := hαc, hβc := hβc, hαa := hαa, hβm := hβm, hab := hab,
      hode := fun t ht => ⟨(hode t ht).1, (hode t ht).2.2⟩,
      hαT := hαT, hβT := hβT, hβ00 := hβ00 }
    hcase hmps hslack hcont hafter hsupp
