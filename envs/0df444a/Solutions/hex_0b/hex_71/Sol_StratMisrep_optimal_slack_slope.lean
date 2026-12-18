-- Prove2me | solution 1 for StratMisrep.optimal_slack_slope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:12:32.757562+00:00
-- url     : https://prove2.me/submissions/3dc91283-6103-4331-a87c-fada5cc86a45

import Mathlib
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions
import Definitions.hex_7b.hex_ac.Def_StratMisrep_Valpha
import Theorems.hex_8e.hex_5f.Thm_StratMisrep_lemma_6

-- ==== Infra

open MeasureTheory Set

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable (D : ValueDist)

lemma integrableOn_f : IntegrableOn D.f (Icc D.lo D.hi) := by
  have := D.f_intervalIntegrable
  rwa [intervalIntegrable_iff_integrableOn_Icc_of_le D.lo_lt_hi.le] at this

lemma law_apply {s : Set ℝ} (hs : MeasurableSet s) :
    D.law s = ∫⁻ x in s ∩ Icc D.lo D.hi, ENNReal.ofReal (D.f x) := by
  rw [ValueDist.law, withDensity_apply _ hs, Measure.restrict_restrict hs]

lemma law_univ : D.law univ = 1 := by
  rw [law_apply D MeasurableSet.univ, univ_inter,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_f D)
      (ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (D.f_pos x hx).le))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le D.lo_lt_hi.le,
    D.f_integral]
  simp

instance isProb : IsProbabilityMeasure D.law := ⟨law_univ D⟩

lemma law_compl : D.law (Icc D.lo D.hi)ᶜ = 0 := by
  rw [law_apply D measurableSet_Icc.compl]
  simp

lemma ae_mem : ∀ᵐ x ∂D.law, x ∈ Icc D.lo D.hi := by
  exact mem_ae_iff.2 (law_compl D)

lemma integral_eq_Icc (g : ℝ → ℝ) : ∫ x, g x ∂D.law = ∫ x in Icc D.lo D.hi, g x ∂D.law := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem D)]

lemma cdf_mono : Monotone D.cdf := by
  intro x y hxy
  unfold ValueDist.cdf
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 hxy))

lemma cdf_nonneg (x : ℝ) : 0 ≤ D.cdf x := ENNReal.toReal_nonneg

lemma cdf_le_one (x : ℝ) : D.cdf x ≤ 1 := by
  unfold ValueDist.cdf
  have : D.law (Iic x) ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

lemma cdf_measurable : Measurable D.cdf := (cdf_mono D).measurable

lemma cdf_eq_integral {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) :
    D.cdf θ = ∫ x in D.lo..θ, D.f x := by
  have hle : D.lo ≤ θ := hθ.1
  have hhi : θ ≤ D.hi := hθ.2
  have hlaw : D.law (Iic θ) = ∫⁻ x in Icc D.lo θ, ENNReal.ofReal (D.f x) := by
    rw [law_apply D measurableSet_Iic]
    have hinter : Iic θ ∩ Icc D.lo D.hi = Icc D.lo θ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨hx1, hx2, _⟩ => ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ => ⟨hx2, hx1, hx2.trans hhi⟩⟩
    rw [hinter]
  have hint_icc : IntegrableOn D.f (Icc D.lo θ) volume :=
    (integrableOn_f D).mono_set (Icc_subset_Icc le_rfl hhi)
  have hnn : ∀ᵐ x ∂(volume.restrict (Icc D.lo θ)), 0 ≤ D.f x :=
    ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (D.f_pos x ⟨hx.1, hx.2.trans hhi⟩).le)
  rw [ValueDist.cdf, hlaw, ← ofReal_integral_eq_lintegral_ofReal hint_icc hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), intervalIntegral.integral_of_le hle,
    integral_Icc_eq_integral_Ioc]

lemma cdf_lo : D.cdf D.lo = 0 := by
  rw [cdf_eq_integral D ⟨le_rfl, D.lo_lt_hi.le⟩]; simp

lemma cdf_hi : D.cdf D.hi = 1 := by
  rw [cdf_eq_integral D ⟨D.lo_lt_hi.le, le_rfl⟩, D.f_integral]

lemma cdf_sub {x y : ℝ} (hx : D.lo ≤ x) (hxy : x ≤ y) (hy : y ≤ D.hi) :
    D.cdf y - D.cdf x = ∫ t in x..y, D.f t := by
  have h1 : IntervalIntegrable D.f volume D.lo x :=
    D.f_intervalIntegrable.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc.mpr (Or.inl ⟨hx, hxy.trans hy⟩)))
  have h2 : IntervalIntegrable D.f volume x y :=
    D.f_intervalIntegrable.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hx, hxy.trans hy⟩))
      (mem_uIcc.mpr (Or.inl ⟨hx.trans hxy, hy⟩)))
  rw [cdf_eq_integral D ⟨hx, hxy.trans hy⟩, cdf_eq_integral D ⟨hx.trans hxy, hy⟩,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

lemma f_ii {x y : ℝ} (hx : D.lo ≤ x) (hxy : x ≤ y) (hy : y ≤ D.hi) :
    IntervalIntegrable D.f volume x y :=
  D.f_intervalIntegrable.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hx, hxy.trans hy⟩))
    (mem_uIcc.mpr (Or.inl ⟨hx.trans hxy, hy⟩)))

lemma f_continuousOn {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2) :
    ContinuousOn D.f (Icc D.lo D.hi) := by
  intro x hx
  obtain ⟨d, hd, -⟩ := (hA.2.2.2 x hx).2.2
  exact hd.continuousWithinAt

lemma cdf_sub_ge {β : ℝ} (hβ : ∀ x ∈ Icc D.lo D.hi, β ≤ D.f x) {x y : ℝ} (hx : D.lo ≤ x)
    (hxy : x ≤ y) (hy : y ≤ D.hi) : β * (y - x) ≤ D.cdf y - D.cdf x := by
  rw [cdf_sub D hx hxy hy]
  have : ∫ _ in x..y, β = β * (y - x) := by simp; ring
  rw [← this]
  exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const (f_ii D hx hxy hy)
    (fun t ht => hβ t ⟨hx.trans ht.1, ht.2.trans hy⟩)

lemma cdf_sub_le {β : ℝ} (hβ : ∀ x ∈ Icc D.lo D.hi, D.f x ≤ β) {x y : ℝ} (hx : D.lo ≤ x)
    (hxy : x ≤ y) (hy : y ≤ D.hi) : D.cdf y - D.cdf x ≤ β * (y - x) := by
  rw [cdf_sub D hx hxy hy]
  have : ∫ _ in x..y, β = β * (y - x) := by simp; ring
  rw [← this]
  exact intervalIntegral.integral_mono_on hxy (f_ii D hx hxy hy) intervalIntegrable_const
    (fun t ht => hβ t ⟨hx.trans ht.1, ht.2.trans hy⟩)

lemma subst (hfc : ContinuousOn D.f (Icc D.lo D.hi)) (φ : ℝ → ℝ) (hφ : Continuous φ)
    {a b : ℝ} (ha : D.lo ≤ a) (hab : a ≤ b) (hb : b ≤ D.hi) :
    ∫ x in Icc a b, φ (D.cdf x) ∂D.law = ∫ u in D.cdf a..D.cdf b, φ u := by
  have hsub : Icc a b ⊆ Icc D.lo D.hi := Icc_subset_Icc ha hb
  have hmeasρ : Measurable (fun x => ENNReal.ofReal (D.f x)) :=
    ENNReal.measurable_ofReal.comp D.f_measurable
  have step1 : ∫ x in Icc a b, φ (D.cdf x) ∂D.law = ∫ x in Icc a b, D.f x * φ (D.cdf x) := by
    rw [ValueDist.law, restrict_withDensity measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hsub,
      integral_withDensity_eq_integral_toReal_smul hmeasρ
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (D.f_pos x (hsub hx)).le]
  rw [step1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  set G : ℝ → ℝ := fun x => ∫ t in D.lo..x, D.f t with hG
  set Φ : ℝ → ℝ := fun u => ∫ t in (0:ℝ)..u, φ t with hΦdef
  have hGeq : ∀ x ∈ Icc a b, D.cdf x = G x := fun x hx => cdf_eq_integral D (hsub hx)
  have hΦ : ∀ y, HasDerivAt Φ (φ y) y := fun y => (hφ.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun y => (hΦ y).continuousAt
  have hGd : ∀ x ∈ Ioo a b, HasDerivAt G (D.f x) x := by
    intro x hx
    have hxI : x ∈ Ioo D.lo D.hi := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    apply intervalIntegral.integral_hasDerivAt_right
    · exact f_ii D le_rfl hxI.1.le hxI.2.le
    · exact D.f_measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    · exact hfc.continuousAt (Icc_mem_nhds hxI.1 hxI.2)
  have hGc : ContinuousOn G (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := D.f)
      (a := D.lo) (b := D.hi) (by rw [uIcc_of_le D.lo_lt_hi.le]; exact integrableOn_f D)
    rw [uIcc_of_le D.lo_lt_hi.le] at this
    exact this.mono hsub
  have key : ∫ x in a..b, φ (G x) * D.f x = Φ (G b) - Φ (G a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    · exact hΦc.comp_continuousOn hGc
    · intro x hx; exact (hΦ (G x)).comp x (hGd x hx)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact (hφ.comp_continuousOn hGc).mul (hfc.mono hsub)
  have h2 : ∫ x in a..b, D.f x * φ (D.cdf x) = ∫ x in a..b, φ (G x) * D.f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only
    rw [hGeq x hx, mul_comm]
  rw [h2, key, hGeq a ⟨le_rfl, hab⟩, hGeq b ⟨hab, le_rfl⟩]
  simp only [Φ]
  rw [intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable _ _)
    (hφ.intervalIntegrable _ _)]

lemma subst_full (hfc : ContinuousOn D.f (Icc D.lo D.hi)) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ x, φ (D.cdf x) ∂D.law = ∫ u in (0:ℝ)..1, φ u := by
  rw [integral_eq_Icc, subst D hfc φ hφ le_rfl D.lo_lt_hi.le le_rfl, cdf_lo, cdf_hi]

lemma integrable_comp_cdf (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Integrable (fun x => φ (D.cdf x)) D.law := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  refine Integrable.of_bound (hφ.measurable.comp (cdf_measurable D)).aestronglyMeasurable C
    (ae_of_all _ (fun x => hC _ ⟨cdf_nonneg D x, cdf_le_one D x⟩))

lemma QE_one (n : ℕ) (θ : ℝ) : QE D n 1 θ = D.cdf θ ^ (n - 1) := by
  simp [QE]

/-- the quantile-space majorant of an implementable utility for the winner-take-all rule -/
noncomputable def hfun (n : ℕ) (K c u : ℝ) : ℝ := (min u c) ^ (n - 1) + K * max (u - c) 0

lemma hfun_cont (n : ℕ) (K c : ℝ) : Continuous (hfun n K c) := by
  unfold hfun; fun_prop

lemma U_le_hfun {b1lo b1hi b2 η : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η) {n : ℕ}
    (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (U : ℝ → ℝ)
    (hU : ∀ θ ∈ Icc D.lo D.hi, ∀ t ∈ Icc D.lo θ, U θ ≤ QE D n 1 t + η * (θ - t))
    {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) : U θ ≤ hfun n (η / b1lo) c (D.cdf θ) := by
  have hβ : 0 < b1lo := hA.1
  have hβf : ∀ x ∈ Icc D.lo D.hi, b1lo ≤ D.f x := fun x hx => (hA.2.2.2 x hx).1
  set u := D.cdf θ with hu
  have hK : 0 ≤ η / b1lo := (div_pos hη hβ).le
  unfold hfun
  by_cases huc : u ≤ c
  · have := hU θ hθ θ ⟨hθ.1, le_rfl⟩
    rw [QE_one, sub_self, mul_zero, add_zero] at this
    rw [min_eq_left huc]
    have : 0 ≤ η / b1lo * max (u - c) 0 := mul_nonneg hK (le_max_right _ _)
    linarith
  · push Not at huc
    rw [min_eq_right huc.le, max_eq_left (by linarith)]
    set s := (u - c) / b1lo with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hβ.le
    have hcn : 0 ≤ c ^ (n - 1) := pow_nonneg hc0 _
    have hηs : η * s = η / b1lo * (u - c) := by rw [hs]; ring
    by_cases hlo : D.lo ≤ θ - s
    · have h1 := hU θ hθ (θ - s) ⟨hlo, by linarith⟩
      have h2 := cdf_sub_ge D hβf hlo (by linarith : θ - s ≤ θ) hθ.2
      have h3 : D.cdf (θ - s) ≤ c := by
        have : b1lo * (θ - (θ - s)) = u - c := by rw [hs]; field_simp; ring
        linarith
      have h4 : D.cdf (θ - s) ^ (n - 1) ≤ c ^ (n - 1) :=
        pow_le_pow_left₀ (cdf_nonneg D _) h3 _
      rw [QE_one] at h1
      have : θ - (θ - s) = s := by ring
      rw [this, hηs] at h1
      linarith
    · push Not at hlo
      have h1 := hU θ hθ D.lo ⟨le_rfl, hθ.1⟩
      rw [QE_one, cdf_lo, zero_pow (by omega), zero_add] at h1
      have : η * (θ - D.lo) ≤ η * s := mul_le_mul_of_nonneg_left (by linarith) hη.le
      linarith

lemma integral_hfun {n : ℕ} (hn : 2 ≤ n) {K c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ u in (0:ℝ)..1, hfun n K c u = c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2 := by
  have hcont := hfun_cont n K c
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  have e1 : ∫ u in (0:ℝ)..c, hfun n K c u = ∫ u in (0:ℝ)..c, u ^ (n - 1) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc0] at hu
    simp only [hfun]
    rw [min_eq_left hu.2, max_eq_right (by linarith [hu.2]), mul_zero, add_zero]
  have e2 : ∫ u in c..1, hfun n K c u = ∫ u in c..1, (c ^ (n - 1) + K * (u - c)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc1] at hu
    simp only [hfun]
    rw [min_eq_right hu.1, max_eq_left (by linarith [hu.1])]
  rw [e1, e2, integral_pow]
  have e3 : ∫ u in c..1, (c ^ (n - 1) + K * (u - c)) =
      (c ^ (n - 1) * 1 + K / 2 * (1 - c) ^ 2) - (c ^ (n - 1) * c + K / 2 * (c - c) ^ 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => c ^ (n - 1) * u + K / 2 * (u - c) ^ 2)
    · intro x _
      have := ((hasDerivAt_id x).const_mul (c ^ (n - 1))).add
        ((((hasDerivAt_id x).sub_const c).pow 2).const_mul (K / 2))
      convert this using 1
      · funext y; simp only [Pi.add_apply, Pi.pow_apply, id]
      · simp; ring
    · exact (by fun_prop : Continuous fun u => c ^ (n - 1) + K * (u - c)).intervalIntegrable _ _
  rw [e3]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  have : (((n - 1 : ℕ) : ℝ) + 1) = n := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this, zero_pow (by omega)]
  ring

lemma exp_tail_bound {m : ℝ} (hm : 1 ≤ m) : (1 + m) * Real.exp (-(m / 2)) ≤ 16 / m := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0:ℝ) ≤ m / 2)
  have hpos : 0 < Real.exp (m / 2) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos (by linarith)]
  nlinarith

lemma pow_le_exp {m : ℝ} {n : ℕ} (hn : 2 ≤ n) (hm0 : 0 ≤ m) (hmn : m ≤ n) :
    (1 - m / n) ^ (n - 1) ≤ Real.exp (-(m / 2)) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h0 : 0 ≤ 1 - m / n := by rw [sub_nonneg, div_le_one hnpos]; exact hmn
  have h1 : 1 - m / n ≤ Real.exp (-(m / n)) := by linarith [Real.add_one_le_exp (-(m / n))]
  calc (1 - m / n) ^ (n - 1) ≤ Real.exp (-(m / n)) ^ (n - 1) := pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-(m / n) * ((n - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(m / 2)) := by
        apply Real.exp_le_exp.2
        rw [Nat.cast_sub (by omega)]
        push_cast
        have : (2:ℝ) ≤ n := by exact_mod_cast hn
        rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ hnpos]
        nlinarith

/-- The total utility in any incentive-compatible implementation of the winner-take-all rule
vanishes as `n → ∞`. -/
lemma wta_vanish {b1lo b1hi b2 η : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η) :
    ∀ ε > 0, ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ U : ℝ → ℝ,
      (∀ θ ∈ Icc D.lo D.hi, ∀ t ∈ Icc D.lo θ, U θ ≤ QE D n 1 t + η * (θ - t)) →
      (n : ℝ) * ∫ θ, U θ ∂D.law ≤ ε := by
  intro ε hε
  have hβ : 0 < b1lo := hA.1
  set K := η / b1lo with hKdef
  have hK : 0 < K := div_pos hη hβ
  set m : ℝ := 32 / ε + 1 with hmdef
  have hm1 : 1 ≤ m := by have : 0 < 32 / ε := by positivity
                         linarith
  refine ⟨⌈max m (K * m ^ 2 / ε)⌉₊ + 2, by omega, fun n hn U hU => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnR : (⌈max m (K * m ^ 2 / ε)⌉₊ : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hceil := Nat.le_ceil (max m (K * m ^ 2 / ε))
  have hmn : m ≤ n := by linarith [le_max_left m (K * m ^ 2 / ε)]
  have hKn : K * m ^ 2 / ε ≤ n := by linarith [le_max_right m (K * m ^ 2 / ε)]
  have hnpos : (0:ℝ) < n := by linarith
  set c := 1 - m / n with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef, sub_nonneg, div_le_one hnpos]; exact hmn
  have hc1 : c ≤ 1 := by rw [hcdef]; have : 0 ≤ m / n := by positivity
                         linarith
  have hfc := f_continuousOn D hA
  have hpt : ∀ᵐ θ ∂D.law, U θ ≤ hfun n K c (D.cdf θ) :=
    (ae_mem D).mono (fun θ hθ => U_le_hfun D hA hη hn2 hc0 U hU hθ)
  have hI : ∫ θ, hfun n K c (D.cdf θ) ∂D.law =
      c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2 := by
    rw [subst_full D hfc _ (hfun_cont n K c), integral_hfun hn2 hc0 hc1]
  have hform0 : 0 ≤ c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2 := by
    have : 0 ≤ 1 - c := by linarith
    positivity
  have hle : ∫ θ, U θ ∂D.law ≤ c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2 := by
    by_cases hint : Integrable U D.law
    · rw [← hI]
      exact integral_mono_ae hint (integrable_comp_cdf D _ (hfun_cont n K c)) hpt
    · rw [integral_undef hint]; exact hform0
  have h1c : 1 - c = m / n := by rw [hcdef]; ring
  have hcn : c ^ n ≤ c ^ (n - 1) := by
    calc c ^ n = c ^ (n - 1) * c := by rw [← pow_succ]; congr 1; omega
      _ ≤ c ^ (n - 1) * 1 := mul_le_mul_of_nonneg_left hc1 (pow_nonneg hc0 _)
      _ = c ^ (n - 1) := mul_one _
  have hexp := pow_le_exp hn2 (by linarith) hmn
  have htail := exp_tail_bound hm1
  have h16 : 16 / m ≤ ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    rw [hmdef]; field_simp; nlinarith
  have hK2 : K * m ^ 2 / (2 * n) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).1 hKn
    nlinarith
  calc (n : ℝ) * ∫ θ, U θ ∂D.law
      ≤ n * (c ^ n / n + (1 - c) * c ^ (n - 1) + K * (1 - c) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hle hnpos.le
    _ = c ^ n + m * c ^ (n - 1) + K * m ^ 2 / (2 * n) := by
        rw [h1c]; field_simp
    _ ≤ (1 + m) * Real.exp (-(m / 2)) + K * m ^ 2 / (2 * n) := by
        have : c ^ n + m * c ^ (n - 1) ≤ (1 + m) * c ^ (n - 1) := by nlinarith
        have h2 : (1 + m) * c ^ (n - 1) ≤ (1 + m) * Real.exp (-(m / 2)) :=
          mul_le_mul_of_nonneg_left hexp (by linarith)
        linarith
    _ ≤ ε := by linarith

end SMInfra

-- ==== T3

open MeasureTheory Set

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable (D : ValueDist)

lemma pow_le_inv {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (n : ℕ) :
    v ^ n ≤ 1 / (1 + n * (1 - v)) := by
  set s := 1 - v
  have hs0 : 0 ≤ s := by simp [s]; linarith
  have h1 : 1 + n * s ≤ (1 + s) ^ n := one_add_mul_le_pow (by linarith) n
  have hpos : 0 < 1 + n * s := by positivity
  have h2 : v ^ n * (1 + s) ^ n ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    have : v * (1 + s) = 1 - s ^ 2 := by simp [s]; ring
    rw [this]; nlinarith
  rw [le_div_iff₀ hpos]
  calc v ^ n * (1 + n * s) ≤ v ^ n * (1 + s) ^ n :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hv0 _)
    _ ≤ 1 := h2

/-- the no-effort ramp in quantile space -/
noncomputable def gfun (L c u : ℝ) : ℝ := L * max (u - c) 0

lemma gfun_cont (L c : ℝ) : Continuous (gfun L c) := by unfold gfun; fun_prop

lemma integral_gfun {L c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ u in (0:ℝ)..1, gfun L c u = L * (1 - c) ^ 2 / 2 := by
  have hcont := gfun_cont L c
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  have e1 : ∫ u in (0:ℝ)..c, gfun L c u = ∫ u in (0:ℝ)..c, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc0] at hu
    simp only [gfun]
    rw [max_eq_right (by linarith [hu.2]), mul_zero]
  have e2 : ∫ u in c..1, gfun L c u = ∫ u in c..1, L * (u - c) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc1] at hu
    simp only [gfun]
    rw [max_eq_left (by linarith [hu.1])]
  rw [e1, e2]
  have e3 : ∫ u in c..1, L * (u - c) = (L / 2 * (1 - c) ^ 2) - (L / 2 * (c - c) ^ 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => L / 2 * (u - c) ^ 2)
    · intro x _
      have h1 : HasDerivAt (fun u : ℝ => u - c) 1 x := (hasDerivAt_id' x).sub_const c
      exact ((h1.fun_pow 2).const_mul (L / 2)).congr_deriv (by norm_num; ring)
    · exact (by fun_prop : Continuous fun u => L * (u - c)).intervalIntegrable _ _
  rw [e3]
  simp; ring

/-- (ĉIF) for the ramp, in quantile space. -/
lemma cif_num {n : ℕ} (hn : 1 ≤ n) {L a ε0 : ℝ} (hL : 0 < L) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hε0 : 0 < ε0) (hmass : L * a ^ 2 / 2 ≤ (1 - ε0) / n) (hLa : L * a * (1 + 1 / ε0) ≤ 1)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∫ u in v..1, gfun L (1 - a) u ≤ (1 - v ^ n) / n := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hcont := gfun_cont L (1 - a)
  have hgnn : ∀ u, 0 ≤ gfun L (1 - a) u := fun u => mul_nonneg hL.le (le_max_right _ _)
  -- bound A
  have hA : ∫ u in v..1, gfun L (1 - a) u ≤ L * a * (1 - v) := by
    have : ∫ _ in v..1, L * a = L * a * (1 - v) := by simp; ring
    rw [← this]
    apply intervalIntegral.integral_mono_on hv1 (hcont.intervalIntegrable _ _)
      intervalIntegrable_const
    intro u hu
    simp only [gfun]
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply max_le (by linarith [hu.2]) ha0
  -- bound B
  have hB : ∫ u in v..1, gfun L (1 - a) u ≤ (1 - ε0) / n := by
    have h := intervalIntegral.integral_mono_interval (μ := volume) (c := 0) (d := 1) hv0 hv1 le_rfl
      (ae_of_all _ (fun u => hgnn u)) (hcont.intervalIntegrable _ _)
    rw [integral_gfun (by linarith) (by linarith)] at h
    have : (1 - (1 - a)) = a := by ring
    rw [this] at h
    linarith
  have hpow := pow_le_inv hv0 hv1 n
  have hT : 0 < 1 + 1 / ε0 := by positivity
  by_cases hs : (1 / ε0) ≤ n * (1 - v)
  · -- v^n ≤ ε0
    have h1 : v ^ n ≤ ε0 := by
      calc v ^ n ≤ 1 / (1 + n * (1 - v)) := hpow
        _ ≤ 1 / (1 + 1 / ε0) := by
          apply one_div_le_one_div_of_le hT; linarith
        _ ≤ ε0 := by
          rw [div_le_iff₀ hT]; field_simp; linarith
    calc ∫ u in v..1, gfun L (1 - a) u ≤ (1 - ε0) / n := hB
      _ ≤ (1 - v ^ n) / n := by
        apply div_le_div_of_nonneg_right _ hnpos.le; linarith
  · push Not at hs
    have hs0 : 0 ≤ 1 - v := by linarith
    have hden : 0 < 1 + n * (1 - v) := by positivity
    have h1 : (1 - v) / (1 + 1 / ε0) ≤ (1 - v ^ n) / n := by
      have h2 : (1 - v) / (1 + 1 / ε0) ≤ (1 - v) / (1 + n * (1 - v)) := by
        apply div_le_div_of_nonneg_left hs0 hden; linarith
      have h3 : (1 - v) / (1 + n * (1 - v)) ≤ (1 - v ^ n) / n := by
        rw [div_le_div_iff₀ hden hnpos]
        have := (le_div_iff₀ hden).1 hpow
        nlinarith
      linarith
    have h4 : L * a * (1 - v) ≤ (1 - v) / (1 + 1 / ε0) := by
      rw [le_div_iff₀ hT]
      nlinarith
    linarith

variable {D}

lemma U_integrable {η : ℝ} {Q U : ℝ → ℝ} (hIC : ICcond D η Q U) : Integrable U D.law := by
  have hlip : LipschitzOnWith (Real.toNNReal η) U (Icc D.lo D.hi) := by
    apply LipschitzOnWith.of_le_add_mul'
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · have h1 := (hIC.1 x hx y hy hxy).1
      have : 0 ≤ η * dist x y := by
        have h2 := (hIC.1 x hx y hy hxy).2
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        nlinarith
      linarith
    · have h2 := (hIC.1 y hy x hx hxy).2
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
  have hcont : ContinuousOn U (Icc D.lo D.hi) := hlip.continuousOn
  have hmeas : AEStronglyMeasurable U D.law :=
    (hcont.aestronglyMeasurable measurableSet_Icc).mono_ac
      (withDensity_absolutelyContinuous _ _)
  refine Integrable.of_bound hmeas (|U D.lo| + |η| * (D.hi - D.lo)) ((ae_mem D).mono ?_)
  intro θ hθ
  have h := hIC.1 D.lo ⟨le_rfl, D.lo_lt_hi.le⟩ θ hθ hθ.1
  rw [Real.norm_eq_abs, abs_le]
  have hη' : η * (θ - D.lo) ≤ |η| * (D.hi - D.lo) := by
    calc η * (θ - D.lo) ≤ |η| * (θ - D.lo) :=
          mul_le_mul_of_nonneg_right (le_abs_self η) (by linarith [hθ.1])
      _ ≤ |η| * (D.hi - D.lo) := mul_le_mul_of_nonneg_left (by linarith [hθ.2]) (abs_nonneg _)
  have := abs_nonneg (U D.lo)
  have := neg_abs_le (U D.lo)
  have := le_abs_self (U D.lo)
  have := abs_nonneg η
  have hhl : (0:ℝ) ≤ D.hi - D.lo := by linarith [D.lo_lt_hi]
  constructor <;> nlinarith [mul_nonneg (abs_nonneg η) hhl]

lemma obj_le {η α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n k : ℕ} {Q U : ℝ → ℝ}
    (hadm : Admissible D η n k Q U) : obj D α Q U ≤ α * D.hi + (1 - α) := by
  unfold obj
  have hpt : ∀ᵐ θ ∂D.law, α * θ * Q θ + (1 - α) * U θ ≤ α * D.hi + (1 - α) := by
    refine (ae_mem D).mono (fun θ hθ => ?_)
    have hQ := hadm.1 θ hθ
    have hUQ := hadm.2.2.2.2.1 θ hθ
    have hθ0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
    have h1 : θ * Q θ ≤ D.hi := by nlinarith [hθ.2]
    have h2 : α * θ * Q θ ≤ α * D.hi := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hα0
    have h3 : (1 - α) * U θ ≤ (1 - α) * 1 :=
      mul_le_mul_of_nonneg_left (hUQ.trans hQ.2) (by linarith)
    linarith
  by_cases hint : Integrable (fun θ => α * θ * Q θ + (1 - α) * U θ) D.law
  · calc ∫ θ, (α * θ * Q θ + (1 - α) * U θ) ∂D.law ≤ ∫ _, (α * D.hi + (1 - α)) ∂D.law :=
          integral_mono_ae hint (integrable_const _) hpt
      _ = α * D.hi + (1 - α) := by simp
  · rw [integral_undef hint]
    have : 0 ≤ α * D.hi := mul_nonneg hα0 (D.lo_nonneg.trans D.lo_lt_hi.le)
    linarith

lemma bdd_Vhat {η α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n k : ℕ) :
    BddAbove {v | ∃ Q U, Admissible D η n k Q U ∧ obj D α Q U = v} :=
  ⟨α * D.hi + (1 - α), by rintro _ ⟨Q, U, h, rfl⟩; exact obj_le hα0 hα1 h⟩

lemma integral_QE {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ, D.hi * QE D n 1 θ ∂D.law = D.hi / n := by
  simp_rw [QE_one]
  rw [subst_full D (f_continuousOn D hA) (fun u => D.hi * u ^ (n - 1)) (by fun_prop)]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  have : (((n - 1 : ℕ) : ℝ) + 1) = n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [this, zero_pow (by omega)]
  ring

lemma Valpha_le {b1lo b1hi b2 η α : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hsmall : ∀ U : ℝ → ℝ,
      (∀ θ ∈ Icc D.lo D.hi, ∀ t ∈ Icc D.lo θ, U θ ≤ QE D n 1 t + η * (θ - t)) →
      (n : ℝ) * ∫ θ, U θ ∂D.law ≤ B) :
    Valpha D η α n 1 (QE D n 1) ≤ (α * D.hi + (1 - α) * B) / n := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hhi : 0 ≤ D.hi := D.lo_nonneg.trans D.lo_lt_hi.le
  apply Real.sSup_le _ (by have : 0 ≤ 1 - α := by linarith
                           positivity)
  rintro v ⟨U, -, hadm, rfl⟩
  have hIC := hadm.2.2.2
  have hUint := U_integrable hIC
  have hQEm : Measurable (fun θ => θ * QE D n 1 θ) := by
    simp_rw [QE_one]
    exact measurable_id.mul ((cdf_measurable D).pow_const _)
  have hint1 : Integrable (fun θ => θ * QE D n 1 θ) D.law := by
    refine Integrable.of_bound hQEm.aestronglyMeasurable D.hi ((ae_mem D).mono ?_)
    intro θ hθ
    rw [QE_one, Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ D.cdf θ ^ (n - 1) := pow_nonneg (cdf_nonneg D _) _
    have h1 : D.cdf θ ^ (n - 1) ≤ 1 := pow_le_one₀ (cdf_nonneg D _) (cdf_le_one D _)
    have hθ0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
    constructor <;> nlinarith [hθ.2]
  have hsplit : obj D α (QE D n 1) U =
      α * ∫ θ, θ * QE D n 1 θ ∂D.law + (1 - α) * ∫ θ, U θ ∂D.law := by
    unfold obj
    have : (fun θ => α * θ * QE D n 1 θ + (1 - α) * U θ) =
        fun θ => α * (θ * QE D n 1 θ) + (1 - α) * U θ := by funext θ; ring
    rw [this, integral_add (hint1.const_mul _) (hUint.const_mul _), integral_const_mul,
      integral_const_mul]
  have hθQE : ∫ θ, θ * QE D n 1 θ ∂D.law ≤ D.hi / n := by
    rw [← integral_QE hA hn]
    apply integral_mono_ae hint1
    · simp_rw [QE_one]
      exact integrable_comp_cdf D (fun u => D.hi * u ^ (n - 1)) (by fun_prop)
    · refine (ae_mem D).mono (fun θ hθ => ?_)
      have h0 : 0 ≤ QE D n 1 θ := by rw [QE_one]; exact pow_nonneg (cdf_nonneg D _) _
      exact mul_le_mul_of_nonneg_right hθ.2 h0
  have hU := hsmall U (by
    intro θ hθ t ht
    have htI : t ∈ Icc D.lo D.hi := ⟨ht.1, ht.2.trans hθ.2⟩
    have h1 := (hIC.1 t htI θ hθ ht.2).2
    have h2 := hIC.2.1 t htI
    linarith)
  rw [hsplit]
  have hU' : ∫ θ, U θ ∂D.law ≤ B / n := by
    rw [le_div_iff₀ hnpos]; linarith
  calc α * ∫ θ, θ * QE D n 1 θ ∂D.law + (1 - α) * ∫ θ, U θ ∂D.law
      ≤ α * (D.hi / n) + (1 - α) * (B / n) := by
        gcongr
    _ = (α * D.hi + (1 - α) * B) / n := by ring

lemma max_sub_bounds {x y c : ℝ} (hxy : x ≤ y) :
    0 ≤ max (y - c) 0 - max (x - c) 0 ∧ max (y - c) 0 - max (x - c) 0 ≤ y - x := by
  constructor
  · have : max (x - c) 0 ≤ max (y - c) 0 := max_le_max (by linarith) le_rfl
    linarith
  · rcases le_total (x - c) 0 with h1 | h1 <;> rcases le_total (y - c) 0 with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_left h1, max_eq_left h2]; linarith

lemma cum_QE {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2) {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) :
    cumAlloc D (QE D n 1) θ = (1 - D.cdf θ ^ n) / n := by
  unfold cumAlloc
  simp_rw [QE_one]
  rw [subst D (f_continuousOn D hA) (fun u => u ^ (n - 1)) (by fun_prop) hθ.1 hθ.2 le_rfl,
    cdf_hi, integral_pow]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  have : (((n - 1 : ℕ) : ℝ) + 1) = n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [this, one_pow]

lemma ramp_admissible {b1lo b1hi b2 η : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    {n : ℕ} (hn : 1 ≤ n) {a ε0 : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hε0 : 0 < ε0)
    (hmass : (η / b1hi) * a ^ 2 / 2 ≤ (1 - ε0) / n)
    (hLa : (η / b1hi) * a * (1 + 1 / ε0) ≤ 1) :
    Admissible D η n 1 (fun θ => gfun (η / b1hi) (1 - a) (D.cdf θ))
      (fun θ => gfun (η / b1hi) (1 - a) (D.cdf θ)) := by
  have hB : 0 < b1hi := hA.2.1
  set L := η / b1hi with hLdef
  have hL : 0 < L := div_pos hη hB
  have hLa1 : L * a ≤ 1 := by
    have : L * a ≤ L * a * (1 + 1 / ε0) := by
      have : 0 ≤ L * a := by positivity
      have : 0 ≤ 1 / ε0 := by positivity
      nlinarith
    linarith
  have hBf : ∀ x ∈ Icc D.lo D.hi, D.f x ≤ b1hi := fun x hx => (hA.2.2.2 x hx).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ _
    simp only [gfun]
    refine ⟨mul_nonneg hL.le (le_max_right _ _), ?_⟩
    have : max (D.cdf θ - (1 - a)) 0 ≤ a := max_le (by linarith [cdf_le_one D θ]) ha0
    calc L * max (D.cdf θ - (1 - a)) 0 ≤ L * a := mul_le_mul_of_nonneg_left this hL.le
      _ ≤ 1 := hLa1
  · intro x _ y _ hxy
    simp only [gfun]
    exact mul_le_mul_of_nonneg_left (max_le_max (by linarith [cdf_mono D hxy]) le_rfl) hL.le
  · intro θ hθ
    rw [cum_QE hA hn hθ]
    unfold cumAlloc
    rw [subst D (f_continuousOn D hA) _ (gfun_cont _ _) hθ.1 hθ.2 le_rfl, cdf_hi]
    exact cif_num hn hL ha0 ha1 hε0 hmass hLa (cdf_nonneg D θ) (cdf_le_one D θ)
  · refine ⟨?_, fun θ _ => le_rfl, fun θ _ h => absurd h (lt_irrefl _)⟩
    intro x hx y hy hxy
    simp only [gfun]
    have hF := cdf_mono D hxy
    have hFd := cdf_sub_le D hBf hx.1 hxy hy.2
    obtain ⟨h1, h2⟩ := max_sub_bounds (c := 1 - a) hF
    constructor
    · rw [← mul_sub]; exact mul_nonneg hL.le h1
    · rw [← mul_sub]
      calc L * (max (D.cdf y - (1 - a)) 0 - max (D.cdf x - (1 - a)) 0)
          ≤ L * (D.cdf y - D.cdf x) := mul_le_mul_of_nonneg_left h2 hL.le
        _ ≤ L * (b1hi * (y - x)) := mul_le_mul_of_nonneg_left hFd hL.le
        _ = η * (y - x) := by rw [hLdef]; field_simp

lemma ramp_obj {b1lo b1hi b2 η α : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {a : ℝ} (ha0 : 0 ≤ a) (hLa1 : (η / b1hi) * a ≤ 1) (ha1 : a ≤ 1) :
    (α * (D.hi - a / b1lo) + (1 - α)) * ((η / b1hi) * a ^ 2 / 2) ≤
      obj D α (fun θ => gfun (η / b1hi) (1 - a) (D.cdf θ))
        (fun θ => gfun (η / b1hi) (1 - a) (D.cdf θ)) := by
  have hB : 0 < b1hi := hA.2.1
  have hβ : 0 < b1lo := hA.1
  set L := η / b1hi with hLdef
  have hL : 0 < L := div_pos hη hB
  have hβf : ∀ x ∈ Icc D.lo D.hi, b1lo ≤ D.f x := fun x hx => (hA.2.2.2 x hx).1
  set Q : ℝ → ℝ := fun θ => gfun L (1 - a) (D.cdf θ) with hQ
  set coef := α * (D.hi - a / b1lo) + (1 - α)
  have hQnn : ∀ θ, 0 ≤ Q θ := fun θ => mul_nonneg hL.le (le_max_right _ _)
  have hQ1 : ∀ θ, Q θ ≤ 1 := by
    intro θ
    have : max (D.cdf θ - (1 - a)) 0 ≤ a := max_le (by linarith [cdf_le_one D θ]) ha0
    calc L * max (D.cdf θ - (1 - a)) 0 ≤ L * a := mul_le_mul_of_nonneg_left this hL.le
      _ ≤ 1 := hLa1
  have hlow : ∫ θ, coef * Q θ ∂D.law = coef * (L * a ^ 2 / 2) := by
    rw [subst_full D (f_continuousOn D hA) (fun u => coef * gfun L (1 - a) u)
      (by have := gfun_cont L (1 - a); fun_prop)]
    rw [intervalIntegral.integral_const_mul, integral_gfun (by linarith) (by linarith)]
    ring_nf
  rw [← hlow]
  unfold obj
  have hQm : Measurable Q := (gfun_cont L (1 - a)).measurable.comp (cdf_measurable D)
  apply integral_mono_ae
  · exact integrable_comp_cdf D (fun u => coef * gfun L (1 - a) u)
      (by have := gfun_cont L (1 - a); fun_prop)
  · refine Integrable.of_bound (((measurable_id.const_mul α).mul hQm).add
      (hQm.const_mul _)).aestronglyMeasurable (α * D.hi + 1) ((ae_mem D).mono ?_)
    intro θ hθ
    have hθ0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
    have h0 := hQnn θ
    have h1 := hQ1 θ
    have e1 : 0 ≤ α * θ * Q θ := by positivity
    have e2 : α * θ * Q θ ≤ α * D.hi := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hα0; nlinarith [hθ.2]
    have e3 : 0 ≤ (1 - α) * Q θ := mul_nonneg (by linarith) h0
    have e4 : (1 - α) * Q θ ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  · refine (ae_mem D).mono (fun θ hθ => ?_)
    show coef * Q θ ≤ α * θ * Q θ + (1 - α) * Q θ
    have key : (D.hi - a / b1lo) * Q θ ≤ θ * Q θ := by
      by_cases hc : D.cdf θ ≤ 1 - a
      · have : Q θ = 0 := by
          simp only [hQ, gfun]; rw [max_eq_right (by linarith), mul_zero]
        rw [this]; simp
      · push Not at hc
        have h1 := cdf_sub_ge D hβf hθ.1 hθ.2 le_rfl
        rw [cdf_hi] at h1
        have h2 : D.hi - θ < a / b1lo := by
          rw [lt_div_iff₀ hβ]; nlinarith
        exact mul_le_mul_of_nonneg_right (by linarith) (hQnn θ)
    have : coef * Q θ = α * ((D.hi - a / b1lo) * Q θ) + (1 - α) * Q θ := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left key hα0
    nlinarith

theorem thm3_core {b1lo b1hi b2 η α : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ N : ℕ, ∃ δ : ℝ, 1 < δ ∧ ∀ n ≥ N, δ * Valpha D η α n 1 (QE D n 1) ≤ Vhat D η α n 1 := by
  obtain ⟨hα0, hα1⟩ := hα
  have hβ : 0 < b1lo := hA.1
  have hB : 0 < b1hi := hA.2.1
  have hhi : 0 < D.hi := lt_of_le_of_lt D.lo_nonneg D.lo_lt_hi
  set A := α * D.hi with hAdef
  set Bc := 1 - α with hBcdef
  have hA0 : 0 < A := mul_pos hα0 hhi
  have hBc0 : 0 < Bc := by rw [hBcdef]; linarith
  set ε0 := Bc / (8 * (A + Bc)) with hε0def
  have hε0 : 0 < ε0 := by positivity
  have hε0' : ε0 * (A + Bc) = Bc / 8 := by rw [hε0def]; field_simp
  set M := 1 - ε0 with hMdef
  have hε0lt : ε0 < 1 := by
    rw [hε0def, div_lt_one (by positivity)]; nlinarith
  have hM0 : 0 < M := by rw [hMdef]; linarith
  set L := η / b1hi with hLdef
  have hL : 0 < L := div_pos hη hB
  set γ := min (min (1 / (L * (1 + 1 / ε0))) (b1lo * Bc / (8 * α))) 1 with hγdef
  have hγ : 0 < γ := by
    rw [hγdef]; apply lt_min (lt_min (by positivity) (by positivity)) one_pos
  obtain ⟨N1, hN1, hwta⟩ := wta_vanish D hA hη (1 / 4) (by norm_num)
  refine ⟨max N1 (⌈2 * M / (L * γ ^ 2)⌉₊ + 1), (A + 3 * Bc / 4) / (A + Bc / 4), ?_, ?_⟩
  · rw [one_lt_div (by positivity)]; linarith
  intro n hn
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN2 : ⌈2 * M / (L * γ ^ 2)⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hnR : 2 * M / (L * γ ^ 2) ≤ n := by
    have h1 := Nat.le_ceil (2 * M / (L * γ ^ 2))
    have h2 : ((⌈2 * M / (L * γ ^ 2)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnN2
    push_cast at h2
    linarith
  set a := Real.sqrt (2 * M / (L * n)) with hadef
  have hx0 : 0 ≤ 2 * M / (L * n) := by positivity
  have ha2 : a ^ 2 = 2 * M / (L * n) := Real.sq_sqrt hx0
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have haγ : a ≤ γ := by
    rw [hadef, ← Real.sqrt_sq hγ.le]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hnR
    nlinarith
  have ha1 : a ≤ 1 := haγ.trans (min_le_right _ _)
  have haL : a ≤ 1 / (L * (1 + 1 / ε0)) :=
    haγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have haα : a ≤ b1lo * Bc / (8 * α) :=
    haγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hLa : L * a * (1 + 1 / ε0) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at haL; linarith
  have hLa1 : L * a ≤ 1 := by
    have : 0 ≤ L * a := by positivity
    have : 0 ≤ 1 / ε0 := by positivity
    nlinarith
  have hmassEq : L * a ^ 2 / 2 = M / n := by rw [ha2]; field_simp
  have hmass : L * a ^ 2 / 2 ≤ (1 - ε0) / n := by rw [hmassEq]
  -- lower bound
  have hadm := ramp_admissible hA hη hn1 ha0 ha1 hε0 hmass hLa
  have hlow := ramp_obj hA hη hα0.le hα1.le ha0 hLa1 ha1
  have hV : obj D α (fun θ => gfun L (1 - a) (D.cdf θ)) (fun θ => gfun L (1 - a) (D.cdf θ)) ≤
      Vhat D η α n 1 :=
    le_csSup (bdd_Vhat hα0.le hα1.le n 1) ⟨_, _, hadm, rfl⟩
  have hαa : α * (a / b1lo) ≤ Bc / 8 := by
    rw [le_div_iff₀ (by positivity)] at haα
    rw [mul_div_assoc', div_le_iff₀ hβ]; nlinarith
  have hcoef : (A + 3 * Bc / 4) / n ≤ (α * (D.hi - a / b1lo) + (1 - α)) * (L * a ^ 2 / 2) := by
    rw [hmassEq, mul_div_assoc', div_le_div_iff_of_pos_right hnpos]
    have e : (α * (D.hi - a / b1lo) + (1 - α)) * M = (A + Bc) * M - α * (a / b1lo) * M := by
      rw [hAdef, hBcdef]; ring
    rw [e]
    have e2 : (A + Bc) * M = A + Bc - Bc / 8 := by rw [hMdef, ← hε0']; ring
    have e3 : α * (a / b1lo) * M ≤ Bc / 8 := by
      have : M ≤ 1 := by rw [hMdef]; linarith
      have h0 : 0 ≤ α * (a / b1lo) := by positivity
      nlinarith
    linarith
  -- upper bound
  have hup := Valpha_le hA hη hα0.le hα1.le hn1 (B := 1 / 4) (by norm_num)
    (fun U hU => hwta n hnN1 U hU)
  have hδ0 : 0 < (A + 3 * Bc / 4) / (A + Bc / 4) := by positivity
  calc (A + 3 * Bc / 4) / (A + Bc / 4) * Valpha D η α n 1 (QE D n 1)
      ≤ (A + 3 * Bc / 4) / (A + Bc / 4) * ((α * D.hi + (1 - α) * (1 / 4)) / n) :=
        mul_le_mul_of_nonneg_left hup hδ0.le
    _ = (A + 3 * Bc / 4) / n := by
        rw [← hAdef, ← hBcdef]; field_simp
    _ ≤ _ := hcoef.trans (hlow.trans hV)

end SMInfra

-- ==== Ubar

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

/-- the largest implementable utility for `Q` (formula (2) without the lowest-type cap) -/
noncomputable def Ubar (D : ValueDist) (η : ℝ) (Q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sInf ((fun t => Q t + η * (θ - t)) '' Icc D.lo θ)

variable {D : ValueDist} {η : ℝ} {Q : ℝ → ℝ}

lemma ubar_bdd (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ : ℝ} (hθ : θ ≤ D.hi) :
    BddBelow ((fun t => Q t + η * (θ - t)) '' Icc D.lo θ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have := hQ t ⟨ht.1, ht.2.trans hθ⟩
  have : 0 ≤ η * (θ - t) := mul_nonneg hη (by linarith [ht.2])
  simp only; linarith

lemma ubar_le (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ t : ℝ} (hθ : θ ≤ D.hi)
    (ht : t ∈ Icc D.lo θ) : Ubar D η Q θ ≤ Q t + η * (θ - t) :=
  csInf_le (ubar_bdd hη hQ hθ) ⟨t, ht, rfl⟩

lemma le_ubar {c θ : ℝ} (hθ : D.lo ≤ θ) (h : ∀ t ∈ Icc D.lo θ, c ≤ Q t + η * (θ - t)) :
    c ≤ Ubar D η Q θ :=
  le_csInf ⟨_, ⟨θ, ⟨hθ, le_rfl⟩, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

lemma ubar_nonneg (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ : ℝ}
    (hθ : θ ∈ Icc D.lo D.hi) : 0 ≤ Ubar D η Q θ :=
  le_ubar hθ.1 (fun t ht => by
    have := hQ t ⟨ht.1, ht.2.trans hθ.2⟩
    have : 0 ≤ η * (θ - t) := mul_nonneg hη (by linarith [ht.2])
    linarith)

lemma ubar_le_Q (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ : ℝ}
    (hθ : θ ∈ Icc D.lo D.hi) : Ubar D η Q θ ≤ Q θ := by
  have := ubar_le hη hQ hθ.2 ⟨hθ.1, le_rfl⟩
  simpa using this

lemma ubar_lip (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ) {θ θ' : ℝ}
    (hθ : θ ∈ Icc D.lo D.hi) (hθ' : θ' ≤ D.hi) (hle : θ ≤ θ') :
    Ubar D η Q θ' ≤ Ubar D η Q θ + η * (θ' - θ) := by
  have : Ubar D η Q θ' - η * (θ' - θ) ≤ Ubar D η Q θ := by
    apply le_ubar hθ.1
    intro t ht
    have := ubar_le hη hQ hθ' ⟨ht.1, ht.2.trans hle⟩
    linarith
  linarith

lemma ubar_mono (hη : 0 ≤ η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ)
    (hmono : MonotoneOn Q (Icc D.lo D.hi)) {θ θ' : ℝ}
    (hθ : θ ∈ Icc D.lo D.hi) (hθ' : θ' ≤ D.hi) (hle : θ ≤ θ') :
    Ubar D η Q θ ≤ Ubar D η Q θ' := by
  apply le_ubar (hθ.1.trans hle)
  intro t ht
  rcases le_total t θ with htθ | htθ
  · have := ubar_le hη hQ hθ.2 ⟨ht.1, htθ⟩
    have : η * (θ - t) ≤ η * (θ' - t) := mul_le_mul_of_nonneg_left (by linarith) hη
    linarith
  · have h1 := ubar_le_Q hη hQ hθ
    have h2 := hmono hθ ⟨ht.1, ht.2.trans hθ'⟩ htθ
    have : 0 ≤ η * (θ' - t) := mul_nonneg hη (by linarith [ht.2])
    linarith

lemma ubar_affine (hη : 0 < η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ)
    (hmono : MonotoneOn Q (Icc D.lo D.hi)) {θ θ' : ℝ} (hθ : θ ∈ Icc D.lo D.hi)
    (hθ' : θ' ≤ D.hi) (hle : θ ≤ θ') (hgap : η * (θ' - θ) < Q θ - Ubar D η Q θ) :
    Ubar D η Q θ' = Ubar D η Q θ + η * (θ' - θ) := by
  apply le_antisymm (ubar_lip hη.le hQ hθ hθ' hle)
  apply le_ubar (hθ.1.trans hle)
  intro t ht
  rcases le_total t θ with htθ | htθ
  · have := ubar_le hη.le hQ hθ.2 ⟨ht.1, htθ⟩
    linarith
  · have h2 := hmono hθ ⟨ht.1, ht.2.trans hθ'⟩ htθ
    have : 0 ≤ η * (θ' - t) := mul_nonneg hη.le (by linarith [ht.2])
    linarith

lemma ubar_deriv (hη : 0 < η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ)
    (hmono : MonotoneOn Q (Icc D.lo D.hi)) {θ : ℝ} (hθ : θ ∈ Ico D.lo D.hi)
    (hlt : Ubar D η Q θ < Q θ) : HasDerivWithinAt (Ubar D η Q) η (Ici θ) θ := by
  set g := Q θ - Ubar D η Q θ with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set δ := min (g / η) (D.hi - θ) with hδ
  have hδ0 : 0 < δ := lt_min (div_pos hg0 hη) (by linarith [hθ.2])
  have haff : HasDerivWithinAt (fun x => Ubar D η Q θ + η * (x - θ)) η (Ici θ) θ := by
    have := ((hasDerivAt_id' θ).sub_const θ).const_mul η |>.const_add (Ubar D η Q θ)
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  apply haff.congr_of_eventuallyEq _ (by simp)
  have hmem : Ico θ (θ + δ) ∈ 𝓝[≥] θ := Ico_mem_nhdsGE (by linarith)
  filter_upwards [hmem] with x hx
  have hxhi : x ≤ D.hi := by
    have : δ ≤ D.hi - θ := min_le_right _ _
    linarith [hx.2]
  apply ubar_affine hη hQ hmono ⟨hθ.1, hθ.2.le⟩ hxhi hx.1
  have : x - θ < g / η := by
    have : δ ≤ g / η := min_le_left _ _
    linarith [hx.2]
  rw [lt_div_iff₀ hη] at this
  linarith

lemma ubar_IC (hη : 0 < η) (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ)
    (hmono : MonotoneOn Q (Icc D.lo D.hi)) : ICcond D η Q (Ubar D η Q) := by
  refine ⟨fun θ hθ θ' hθ' hle => ⟨?_, ?_⟩, fun θ hθ => ubar_le_Q hη.le hQ hθ,
    fun θ hθ h => ubar_deriv hη hQ hmono hθ h⟩
  · linarith [ubar_mono hη.le hQ hmono hθ hθ'.2 hle]
  · linarith [ubar_lip hη.le hQ hθ hθ'.2 hle]

lemma IC_le_ubar {U : ℝ → ℝ} (hIC : ICcond D η Q U) {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) :
    U θ ≤ Ubar D η Q θ := by
  apply le_ubar hθ.1
  intro t ht
  have htI : t ∈ Icc D.lo D.hi := ⟨ht.1, ht.2.trans hθ.2⟩
  have h1 := (hIC.1 t htI θ hθ ht.2).2
  have h2 := hIC.2.1 t htI
  linarith

lemma IC_continuousOn {U : ℝ → ℝ} (hIC : ICcond D η Q U) : ContinuousOn U (Icc D.lo D.hi) := by
  have hlip : LipschitzOnWith (Real.toNNReal η) U (Icc D.lo D.hi) := by
    apply LipschitzOnWith.of_le_add_mul'
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · have h1 := (hIC.1 x hx y hy hxy).1
      have : 0 ≤ η * dist x y := by
        have h2 := (hIC.1 x hx y hy hxy).2
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        nlinarith
      linarith
    · have h2 := (hIC.1 y hy x hx hxy).2
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
  exact hlip.continuousOn

lemma law_Icc_pos {a b : ℝ} (ha : D.lo ≤ a) (hab : a < b) (hb : b ≤ D.hi) :
    0 < D.law (Icc a b) := by
  rw [law_apply D measurableSet_Icc, inter_eq_left.2 (Icc_subset_Icc ha hb)]
  rw [lintegral_pos_iff_support (f := fun x => ENNReal.ofReal (D.f x))
    (ENNReal.measurable_ofReal.comp D.f_measurable)]
  have : Icc a b ⊆ Function.support (fun x => ENNReal.ofReal (D.f x)) := by
    intro x hx
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact D.f_pos x ⟨ha.trans hx.1, hx.2.trans hb⟩
  calc (0 : ENNReal) < volume (Icc a b) := by simp [hab]
    _ = (volume.restrict (Icc a b)) (Icc a b) := by simp
    _ ≤ (volume.restrict (Icc a b)) (Function.support fun x => ENNReal.ofReal (D.f x)) :=
        measure_mono this

lemma integral_pos_of_cont {g : ℝ → ℝ} (hg : ContinuousOn g (Icc D.lo D.hi))
    (hg0 : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ g θ) {θ0 : ℝ} (hθ0 : θ0 ∈ Icc D.lo D.hi) (hpos : 0 < g θ0)
    (hint : Integrable g D.law) : 0 < ∫ θ, g θ ∂D.law := by
  rw [integral_pos_iff_support_of_nonneg_ae ((ae_mem D).mono (fun θ hθ => hg0 θ hθ)) hint]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hg θ0 hθ0) (g θ0 / 2) (by linarith)
  set a := max D.lo (θ0 - δ / 2)
  set b := min D.hi (θ0 + δ / 2)
  have hab : a < b := by
    have := D.lo_lt_hi
    simp only [a, b, max_lt_iff, lt_min_iff]
    constructor <;> constructor <;> linarith [hθ0.1, hθ0.2]
  have hsub : Icc a b ⊆ Function.support g := by
    intro x hx
    have hxI : x ∈ Icc D.lo D.hi := ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    have hd : dist x θ0 < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : θ0 - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
      have h2 : x ≤ θ0 + δ / 2 := hx.2.trans (min_le_right _ _)
      constructor <;> linarith
    have := hball hxI hd
    rw [Real.dist_eq, abs_lt] at this
    simp only [Function.mem_support]
    linarith [this.1]
  exact lt_of_lt_of_le (law_Icc_pos (le_max_left _ _) hab (min_le_left _ _)) (measure_mono hsub)

lemma Q_aesm {Q : ℝ → ℝ} (hmono : MonotoneOn Q (Icc D.lo D.hi)) :
    AEStronglyMeasurable Q D.law :=
  ((aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmono).mono_ac
    (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable

lemma Q_integrable {Q : ℝ → ℝ} (hmono : MonotoneOn Q (Icc D.lo D.hi))
    (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ ∧ Q θ ≤ 1) : Integrable Q D.law := by
  refine Integrable.of_bound (Q_aesm hmono) 1 ((ae_mem D).mono (fun θ hθ => ?_))
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hQ θ hθ]

lemma thetaQ_integrable {Q : ℝ → ℝ} (hmono : MonotoneOn Q (Icc D.lo D.hi))
    (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ ∧ Q θ ≤ 1) :
    Integrable (fun θ => θ * Q θ) D.law := by
  refine Integrable.of_bound ((measurable_id.aestronglyMeasurable).mul (Q_aesm hmono)) D.hi
    ((ae_mem D).mono (fun θ hθ => ?_))
  have hθ0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
  have := hQ θ hθ
  rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hθ.2]

lemma optimal_U_eq {α : ℝ} (hα1 : α < 1) (hη : 0 < η) {n k : ℕ} {U : ℝ → ℝ}
    (hopt : IsOptimal D η α n k Q U) : ∀ θ ∈ Icc D.lo D.hi, U θ = Ubar D η Q θ := by
  obtain ⟨⟨hQr, hmono, hcif, hIC⟩, hmax⟩ := hopt
  have hQ0 : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ := fun θ hθ => (hQr θ hθ).1
  have hIC' := ubar_IC hη hQ0 hmono
  have hadm : Admissible D η n k Q (Ubar D η Q) := ⟨hQr, hmono, hcif, hIC'⟩
  have hle := hmax Q (Ubar D η Q) hadm
  by_contra hne
  push Not at hne
  obtain ⟨θ0, hθ0, hne0⟩ := hne
  have hlt : U θ0 < Ubar D η Q θ0 := lt_of_le_of_ne (IC_le_ubar hIC hθ0) hne0
  have hUi := U_integrable hIC
  have hUbi := U_integrable hIC'
  have hTi := (thetaQ_integrable hmono hQr).const_mul α
  have hdiff : obj D α Q (Ubar D η Q) - obj D α Q U =
      (1 - α) * ∫ θ, (Ubar D η Q θ - U θ) ∂D.law := by
    unfold obj
    rw [← integral_const_mul, ← integral_sub]
    · congr 1; funext θ; ring
    · refine (hTi.add (hUbi.const_mul (1 - α))).congr (ae_of_all _ fun θ => ?_)
      simp only [Pi.add_apply]; ring
    · refine (hTi.add (hUi.const_mul (1 - α))).congr (ae_of_all _ fun θ => ?_)
      simp only [Pi.add_apply]; ring
  have hpos : 0 < ∫ θ, (Ubar D η Q θ - U θ) ∂D.law :=
    integral_pos_of_cont ((IC_continuousOn hIC').sub (IC_continuousOn hIC))
      (fun θ hθ => by linarith [IC_le_ubar hIC hθ]) hθ0 (by linarith) (hUbi.sub hUi)
  have : 0 < (1 - α) * ∫ θ, (Ubar D η Q θ - U θ) ∂D.law := mul_pos (by linarith) hpos
  linarith

end SMInfra

-- ==== T2

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma affine_of_rderiv {U : ℝ → ℝ} {η a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn U (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt U η (Ici x) x) :
    ∀ y ∈ Icc a b, U y = U a + η * (y - a) := by
  set φ : ℝ → ℝ := fun x => U x - η * x with hφ
  have hφc : ContinuousOn φ (Icc a b) := hc.sub (continuousOn_const.mul continuousOn_id)
  have key : ∀ a' ∈ Ioo a b, ∀ y ∈ Icc a' b, φ y = φ a' := by
    intro a' ha' y hy
    have h := eq_of_has_deriv_right_eq (f := U) (g := fun x => U a' + η * (x - a'))
      (f' := fun _ => η) (a := a') (b := b)
      (fun x hx => hd x ⟨ha'.1.trans_le hx.1, hx.2⟩)
      (fun x _ => by
        have := ((hasDerivAt_id' x).sub_const a').const_mul η |>.const_add (U a')
        exact (this.congr_deriv (by ring)).hasDerivWithinAt)
      (hc.mono (Icc_subset_Icc ha'.1.le le_rfl)) (by fun_prop) (by ring) y hy
    simp only [hφ, h]; ring
  intro y hy
  rcases eq_or_lt_of_le hy.1 with hya | hya
  · subst hya; ring
  have hφy : φ y = φ a := by
    have h1 : Tendsto φ (𝓝[>] a) (𝓝 (φ a)) := by
      have := (hφc a ⟨le_rfl, hab⟩).mono_of_mem_nhdsWithin
        (s := Ioi a) (mem_of_superset (Ioo_mem_nhdsGT (hya.trans_le hy.2)) Ioo_subset_Icc_self)
      exact this.tendsto
    have h2 : Tendsto φ (𝓝[>] a) (𝓝 (φ y)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hya] with a' ha'
      exact key a' ⟨ha'.1, ha'.2.trans_le hy.2⟩ y ⟨ha'.2.le, hy.2⟩
    exact tendsto_nhds_unique h2 h1
  simp only [hφ] at hφy
  linarith

lemma setIntegral_cdf_lin {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2) {t : ℝ}
    (ht : t ∈ Icc D.lo D.hi) :
    ∫ θ in Icc t D.hi, (D.cdf θ - D.cdf t) ∂D.law = (1 - D.cdf t) ^ 2 / 2 := by
  rw [subst D (f_continuousOn D hA) (fun u => u - D.cdf t) (by fun_prop) ht.1 ht.2 le_rfl, cdf_hi]
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id]
  simp; ring

/-- the convergence half of Theorem 2: an optimal contest of the form of Proposition 1 has its
no-tension cutoff within `√(2β̄₁/(ηβ̲₁² n))` of `θ̄`. -/
lemma cutoff_bound {b1lo b1hi b2 η α : ℝ} (hA : Assumption1 D b1lo b1hi b2) (hη : 0 < η)
    (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) {Q U : ℝ → ℝ} {t1 t2 : ℝ}
    (hopt : IsOptimal D η α n 1 Q U) (hform : PropOneForm D η n 1 Q U t1 t2) :
    (D.hi - t1) ^ 2 ≤ 2 * b1hi / (η * b1lo ^ 2 * n) := by
  have hβ : 0 < b1lo := hA.1
  have hB : 0 < b1hi := hA.2.1
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hlo1, h12, h2hi, -, hNE, hEff⟩ := hform
  have ht1 : t1 ∈ Icc D.lo D.hi := ⟨hlo1, h12.trans h2hi⟩
  obtain ⟨⟨hQr, hmono, hcif, hIC⟩, hmax⟩ := hopt
  have hUc := IC_continuousOn hIC
  -- U is affine with slope η on [t1, hi]
  have haff1 := affine_of_rderiv h12 (hUc.mono (Icc_subset_Icc hlo1 h2hi))
    (fun x hx => (hNE.1 x hx).2)
  have haff2 := affine_of_rderiv h2hi (hUc.mono (Icc_subset_Icc (hlo1.trans h12) le_rfl))
    (fun x hx => (hEff x hx).2.2)
  have haff : ∀ y ∈ Icc t1 D.hi, U y = U t1 + η * (y - t1) := by
    intro y hy
    rcases le_total y t2 with hy2 | hy2
    · exact haff1 y ⟨hy.1, hy2⟩
    · rw [haff2 y ⟨hy2, hy.2⟩, haff1 t2 ⟨h12, le_rfl⟩]; ring
  have hU0 : 0 ≤ U t1 := by
    rw [optimal_U_eq hα1 hη ⟨⟨hQr, hmono, hcif, hIC⟩, hmax⟩ t1 ht1]
    exact ubar_nonneg hη.le (fun θ hθ => (hQr θ hθ).1) ht1
  have hBf : ∀ x ∈ Icc D.lo D.hi, D.f x ≤ b1hi := fun x hx => (hA.2.2.2 x hx).2.1
  have hβf : ∀ x ∈ Icc D.lo D.hi, b1lo ≤ D.f x := fun x hx => (hA.2.2.2 x hx).1
  set c1 := D.cdf t1 with hc1
  have hQge : ∀ θ ∈ Icc t1 D.hi, (η / b1hi) * (D.cdf θ - c1) ≤ Q θ := by
    intro θ hθ
    have h1 := cdf_sub_le D hBf hlo1 hθ.1 hθ.2
    have h2 : (η / b1hi) * (D.cdf θ - c1) ≤ η * (θ - t1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB]; nlinarith
    have h3 := haff θ hθ
    have h4 := hIC.2.1 θ ⟨hlo1.trans hθ.1, hθ.2⟩
    linarith
  have hint1 : ∫ θ in Icc t1 D.hi, (η / b1hi) * (D.cdf θ - c1) ∂D.law =
      (η / b1hi) * ((1 - c1) ^ 2 / 2) := by
    rw [integral_const_mul, setIntegral_cdf_lin hA ht1]
  have hmono_int : ∫ θ in Icc t1 D.hi, (η / b1hi) * (D.cdf θ - c1) ∂D.law ≤
      ∫ θ in Icc t1 D.hi, Q θ ∂D.law := by
    apply setIntegral_mono_on _ (Q_integrable hmono hQr).integrableOn measurableSet_Icc hQge
    exact (integrable_comp_cdf D (fun u => (η / b1hi) * (u - c1)) (by fun_prop)).integrableOn
  have hcum : ∫ θ in Icc t1 D.hi, Q θ ∂D.law ≤ 1 / n := by
    have h1 := hcif t1 ht1
    rw [cum_QE hA hn ht1] at h1
    unfold cumAlloc at h1
    have : 0 ≤ c1 ^ n := pow_nonneg (cdf_nonneg D _) _
    calc ∫ θ in Icc t1 D.hi, Q θ ∂D.law ≤ (1 - c1 ^ n) / n := h1
      _ ≤ 1 / n := by apply div_le_div_of_nonneg_right _ hnpos.le; linarith
  have hsq : (1 - c1) ^ 2 ≤ 2 * b1hi / (η * n) := by
    have h := hint1 ▸ hmono_int.trans hcum
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hnpos] at h
    field_simp at h
    nlinarith
  have hgap : b1lo * (D.hi - t1) ≤ 1 - c1 := by
    have := cdf_sub_ge D hβf hlo1 (h12.trans h2hi) le_rfl
    rw [cdf_hi] at this; exact this
  have hnn : 0 ≤ D.hi - t1 := by linarith
  have h4 : (b1lo * (D.hi - t1)) ^ 2 ≤ (1 - c1) ^ 2 := pow_le_pow_left₀ (by positivity) hgap 2
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hsq
  have h5 : (b1lo * (D.hi - t1)) ^ 2 * (η * n) ≤ (1 - c1) ^ 2 * (η * n) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  have e : (D.hi - t1) ^ 2 * (η * b1lo ^ 2 * n) = (b1lo * (D.hi - t1)) ^ 2 * (η * n) := by ring
  linarith

end SMInfra

-- ==== P1a

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

instance nullSingleton (D : ValueDist) : NullSingletonClass D.law := ⟨fun x => by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (Real.volume_singleton)⟩

lemma law_null_of_disjoint {s : Set ℝ} (hs : Disjoint s (Icc D.lo D.hi)) : D.law s = 0 :=
  measure_mono_null (fun x hx hxI => hs.ne_of_mem hx hxI rfl) (law_compl D)

lemma iic_eq_interval {φ : ℝ → ℝ} (hφ : Integrable φ D.law) (x : ℝ) :
    ∫ θ in Iic x, φ θ ∂D.law = ∫ θ in (D.lo - 1)..x, φ θ ∂D.law := by
  have hnull : D.law (Iic (D.lo - 1)) = 0 :=
    law_null_of_disjoint (Set.disjoint_left.2 fun y hy hyI => by
      have := hy.out; have := hyI.1; linarith)
  rcases le_total (D.lo - 1) x with h | h
  · rw [intervalIntegral.integral_of_le h, ← Iic_union_Ioc_eq_Iic h,
      setIntegral_union (Set.disjoint_left.2 fun y hy hy' => by
        have := hy.out; have := hy'.1; linarith) measurableSet_Ioc hφ.integrableOn hφ.integrableOn,
      setIntegral_measure_zero _ hnull, zero_add]
  · rw [intervalIntegral.integral_of_ge h, setIntegral_measure_zero _
      (measure_mono_null (Iic_subset_Iic.2 h) hnull),
      setIntegral_measure_zero _ (measure_mono_null (fun y hy => (Ioc_subset_Iic_self hy)) hnull)]
    simp

lemma primitive_continuous {φ : ℝ → ℝ} (hφ : Integrable φ D.law) :
    Continuous (fun x => ∫ θ in Iic x, φ θ ∂D.law) := by
  have : (fun x => ∫ θ in Iic x, φ θ ∂D.law) = fun x => ∫ θ in (D.lo - 1)..x, φ θ ∂D.law := by
    funext x; exact iic_eq_interval hφ x
  rw [this]
  exact hφ.continuous_primitive _

lemma cdf_eq_setIntegral (x : ℝ) : D.cdf x = ∫ θ in Iic x, (1 : ℝ) ∂D.law := by
  rw [setIntegral_const, smul_eq_mul, mul_one]
  rfl

lemma cdf_continuous : Continuous D.cdf := by
  have : D.cdf = fun x => ∫ θ in Iic x, (1 : ℝ) ∂D.law := funext cdf_eq_setIntegral
  rw [this]
  exact primitive_continuous (integrable_const 1)

/-! ## The efficient rule -/

lemma QE_continuous (n k : ℕ) : Continuous (QE D n k) := by
  unfold QE
  have := cdf_continuous (D := D)
  fun_prop

lemma QE_nonneg (n k : ℕ) (θ : ℝ) : 0 ≤ QE D n k θ := by
  unfold QE
  apply Finset.sum_nonneg
  intro j _
  have h1 := cdf_nonneg D θ
  have h2 := cdf_le_one D θ
  have : 0 ≤ 1 - D.cdf θ := by linarith
  positivity

lemma QE_lo {n k : ℕ} (hkn : k < n) : QE D n k D.lo = 0 := by
  unfold QE
  apply Finset.sum_eq_zero
  intro j hj
  rw [cdf_lo, zero_pow (by have := Finset.mem_range.1 hj; omega)]
  simp

lemma QE_hi {n k : ℕ} (hk : 1 ≤ k) : QE D n k D.hi = 1 := by
  unfold QE
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [cdf_hi]
  · intro j _
    simp [cdf_hi]

lemma QE_monotoneOn {n k : ℕ} (hkn : k < n) (hconv : ConvexOn ℝ (Icc D.lo D.hi) (QE D n k)) :
    MonotoneOn (QE D n k) (Icc D.lo D.hi) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with hlx | hlx
  · rw [← hlx, QE_lo hkn]; exact QE_nonneg n k y
  · exact hconv.le_right_of_left_le'' (left_mem_Icc.2 D.lo_lt_hi.le) hy hlx hxy
      (by rw [QE_lo hkn]; exact QE_nonneg n k x)

lemma QE_le_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hconv : ConvexOn ℝ (Icc D.lo D.hi) (QE D n k)) {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) :
    QE D n k θ ≤ 1 := by
  rw [← QE_hi (D := D) hk]
  exact QE_monotoneOn hkn hconv hθ (right_mem_Icc.2 D.lo_lt_hi.le) hθ.2

end SMInfra

-- ==== P1b

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-- Stieltjes–Fubini (summation by parts against the law). -/
lemma stieltjes_fubini (W : StieltjesFunction ℝ) {h : ℝ → ℝ} (hh : Integrable h D.law) :
    ∫ θ, W θ * h θ ∂D.law = W D.lo * ∫ θ, h θ ∂D.law +
      ∫ x in Ioc D.lo D.hi, (∫ θ in Ici x, h θ ∂D.law) ∂W.measure := by
  set ν := W.measure.restrict (Ioc D.lo D.hi) with hν
  haveI : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ, W.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hW : ∀ θ ∈ Icc D.lo D.hi,
      W θ = W D.lo + ∫ x, (Iic θ).indicator (fun _ => (1 : ℝ)) x ∂ν := by
    intro θ hθ
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one, hν,
      Measure.real, Measure.restrict_apply measurableSet_Iic]
    have : Iic θ ∩ Ioc D.lo D.hi = Ioc D.lo θ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hθ.2⟩
    rw [this, W.measure_Ioc,
      ENNReal.toReal_ofReal (by linarith [W.mono hθ.1])]
    ring
  have hmeasS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  have hF : Integrable (Function.uncurry fun x θ => (Ici x).indicator h θ) (ν.prod D.law) := by
    have : (Function.uncurry fun x θ => (Ici x).indicator h θ) =
        {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => h p.2) := by
      funext p
      simp only [Function.uncurry, indicator, mem_Ici, mem_ofPred_eq]
    rw [this]
    exact (hh.comp_snd ν).indicator hmeasS
  calc ∫ θ, W θ * h θ ∂D.law
      = ∫ θ, (W D.lo * h θ + ∫ x, (Ici x).indicator h θ ∂ν) ∂D.law := by
        apply integral_congr_ae
        filter_upwards [ae_mem D] with θ hθ
        rw [hW θ hθ, add_mul, ← integral_mul_const]
        congr 1
        congr 1
        funext x
        by_cases hx : x ≤ θ
        · simp [indicator, hx]
        · simp [indicator, hx]
    _ = W D.lo * ∫ θ, h θ ∂D.law + ∫ θ, ∫ x, (Ici x).indicator h θ ∂ν ∂D.law := by
        have h2 : Integrable (fun θ => ∫ x, (Ici x).indicator h θ ∂ν) D.law := hF.integral_prod_right
        rw [integral_add (hh.const_mul _) h2, integral_const_mul]
    _ = _ := by
        rw [← integral_integral_swap hF]
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        rw [integral_indicator measurableSet_Ici]

end SMInfra

-- ==== P1c

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma aesm_of_contOn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc D.lo D.hi)) :
    AEStronglyMeasurable g D.law :=
  (hg.aestronglyMeasurable measurableSet_Icc).mono_ac (withDensity_absolutelyContinuous _ _)

lemma integrable_of_bdd {g : ℝ → ℝ} (hg : AEStronglyMeasurable g D.law) (B : ℝ)
    (hB : ∀ θ ∈ Icc D.lo D.hi, |g θ| ≤ B) : Integrable g D.law :=
  Integrable.of_bound hg B ((ae_mem D).mono fun θ hθ => by rw [Real.norm_eq_abs]; exact hB θ hθ)

lemma integrable_of_contOn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc D.lo D.hi)) :
    Integrable g D.law := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact integrable_of_bdd (aesm_of_contOn hg) B (fun θ hθ => by
    have := hB θ hθ; rwa [Real.norm_eq_abs] at this)

/-! ## The multiplier weight `M` and the reduced weight `c` -/

/-- the cumulative CIF multiplier -/
noncomputable def Mw (α s m θ : ℝ) : ℝ := if θ < s then α * θ + (1 - α) else max m (α * θ)

/-- the weight of `U` in the reduced Lagrangian -/
noncomputable def cw (α s m θ : ℝ) : ℝ := α * θ - Mw α s m θ + (1 - α)

lemma cw_of_lt {α s m θ : ℝ} (h : θ < s) : cw α s m θ = 0 := by
  simp only [cw, Mw, h, if_true]; ring

lemma cw_of_ge {α s m θ : ℝ} (h : s ≤ θ) : cw α s m θ = (1 - α) - max (m - α * θ) 0 := by
  simp only [cw, Mw, not_lt.2 h, if_false]
  rcases le_total m (α * θ) with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h1, max_eq_left (by linarith)]; ring

lemma Mw_sub_nonneg {α s m θ : ℝ} (hα1 : α < 1) : 0 ≤ Mw α s m θ - α * θ := by
  unfold Mw; split_ifs
  · linarith
  · linarith [le_max_right m (α * θ)]

lemma Mw_measurable (α s m : ℝ) : Measurable (Mw α s m) := by
  unfold Mw
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) (by fun_prop)

lemma cw_measurable (α s m : ℝ) : Measurable (cw α s m) := by
  unfold cw; have := Mw_measurable α s m; fun_prop

lemma Mw_mono {α s m : ℝ} (hα : 0 ≤ α) (hJ : α * s + (1 - α) ≤ m) : Monotone (Mw α s m) := by
  intro x y hxy
  unfold Mw
  by_cases hx : x < s <;> by_cases hy : y < s <;> simp only [hx, hy, if_true, if_false]
  · nlinarith
  · exact le_trans (by nlinarith) (le_max_left m _)
  · exact absurd (lt_of_le_of_lt hxy hy) hx
  · exact max_le_max le_rfl (by nlinarith)

lemma Mw_rightCont {α s m : ℝ} (x : ℝ) : ContinuousWithinAt (Mw α s m) (Ici x) x := by
  by_cases hx : x < s
  · have h1 : ContinuousWithinAt (fun θ => α * θ + (1 - α)) (Ici x) x := by fun_prop
    refine h1.congr_of_eventuallyEq ?_ (by simp [Mw, hx])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with θ hθ
    simp [Mw, hθ.out]
  · have h1 : ContinuousWithinAt (fun θ => max m (α * θ)) (Ici x) x := by fun_prop
    refine h1.congr (fun θ hθ => ?_) (by simp [Mw, hx])
    have : ¬ θ < s := fun h => hx (lt_of_le_of_lt hθ.out h)
    simp [Mw, this]

/-- the multiplier as a Stieltjes function -/
noncomputable def MwS {α s m : ℝ} (hα : 0 ≤ α) (hJ : α * s + (1 - α) ≤ m) :
    StieltjesFunction ℝ where
  toFun := Mw α s m
  mono' := Mw_mono hα hJ
  right_continuous' := Mw_rightCont

/-! ## The utility gap `G` -/

noncomputable def clampS (a b θ : ℝ) : ℝ := min (max θ a) b

lemma clampS_mem {a b θ : ℝ} (hab : a ≤ b) : clampS a b θ ∈ Icc a b :=
  ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩

lemma clampS_of_mem {a b θ : ℝ} (h : θ ∈ Icc a b) : clampS a b θ = θ := by
  simp [clampS, max_eq_left h.1, min_eq_left h.2]

lemma clampS_of_le {a b θ : ℝ} (hab : a ≤ b) (h : θ ≤ a) : clampS a b θ = a := by
  simp [clampS, max_eq_right h, min_eq_left hab]

lemma clampS_mono (a b : ℝ) : Monotone (clampS a b) := fun _ _ h =>
  min_le_min_right _ (max_le_max_right _ h)

lemma clampS_cont (a b : ℝ) : Continuous (clampS a b) := by unfold clampS; fun_prop

/-- `G(θ) = η(θ − s) − (U θ − U s)` on `[s, θ̄]`, constant outside. -/
noncomputable def Gw (η s hi : ℝ) (U : ℝ → ℝ) (θ : ℝ) : ℝ :=
  η * (clampS s hi θ - s) - (U (clampS s hi θ) - U s)

section G
variable {η s : ℝ} {Q U : ℝ → ℝ}

lemma Gw_mono (hIC : ICcond D η Q U) (hs : s ∈ Icc D.lo D.hi) : Monotone (Gw η s D.hi U) := by
  intro x y hxy
  have hx := clampS_mem (θ := x) hs.2
  have hy := clampS_mem (θ := y) hs.2
  have hxyc := clampS_mono s D.hi hxy
  have h := hIC.1 _ ⟨hs.1.trans hx.1, hx.2⟩ _ ⟨hs.1.trans hy.1, hy.2⟩ hxyc
  unfold Gw; linarith [h.2]

lemma Gw_cont (hIC : ICcond D η Q U) (hs : s ∈ Icc D.lo D.hi) : Continuous (Gw η s D.hi U) := by
  have hU : Continuous (fun θ => U (clampS s D.hi θ)) :=
    (IC_continuousOn hIC).comp_continuous (clampS_cont _ _)
      (fun θ => ⟨hs.1.trans (clampS_mem hs.2).1, (clampS_mem hs.2).2⟩)
  unfold Gw
  exact ((continuous_const.mul ((clampS_cont s D.hi).sub continuous_const))).sub
    (hU.sub continuous_const)

noncomputable def GwS (hIC : ICcond D η Q U) (hs : s ∈ Icc D.lo D.hi) : StieltjesFunction ℝ where
  toFun := Gw η s D.hi U
  mono' := Gw_mono hIC hs
  right_continuous' := fun x => (Gw_cont hIC hs).continuousWithinAt

lemma Gw_of_le (hs : s ∈ Icc D.lo D.hi) {θ : ℝ} (h : θ ≤ s) : Gw η s D.hi U θ = 0 := by
  simp [Gw, clampS_of_le hs.2 h]

lemma Gw_of_mem {θ : ℝ} (h : θ ∈ Icc s D.hi) : Gw η s D.hi U θ = η * (θ - s) - (U θ - U s) := by
  simp [Gw, clampS_of_mem h]

end G

end SMInfra

-- ==== P1d

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma integrable_mul_of_bdd {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f D.law)
    (hg : AEStronglyMeasurable g D.law) (A B : ℝ) (hA : ∀ θ ∈ Icc D.lo D.hi, |f θ| ≤ A)
    (hB : ∀ θ ∈ Icc D.lo D.hi, |g θ| ≤ B) : Integrable (fun θ => f θ * g θ) D.law :=
  integrable_of_bdd (hf.mul hg) (A * B) (fun θ hθ => by
    rw [abs_mul]
    exact mul_le_mul (hA θ hθ) (hB θ hθ) (abs_nonneg _) ((abs_nonneg _).trans (hA θ hθ)))

lemma bdd_of_contOn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc D.lo D.hi)) :
    ∃ B, ∀ θ ∈ Icc D.lo D.hi, |g θ| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨B, fun θ hθ => by have := hB θ hθ; rwa [Real.norm_eq_abs] at this⟩

lemma Mw_bdd {α s m : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∀ θ ∈ Icc D.lo D.hi, |Mw α s m θ| ≤ |m| + α * D.hi + 1 := by
  intro θ hθ
  have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
  have h1 : α * θ ≤ α * D.hi := mul_le_mul_of_nonneg_left hθ.2 hα.le
  have h2 : 0 ≤ α * θ := mul_nonneg hα.le h0
  have hm := le_abs_self m
  have hm' := neg_abs_le m
  unfold Mw; split_ifs
  · rw [abs_le]; constructor <;> linarith [abs_nonneg m]
  · rw [abs_le]; constructor
    · linarith [le_max_right m (α * θ)]
    · exact max_le (by linarith) (by linarith [abs_nonneg m])

lemma cw_bdd {α s m : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∀ θ ∈ Icc D.lo D.hi, |cw α s m θ| ≤ 2 * (|m| + α * D.hi + 1) := by
  intro θ hθ
  have h := Mw_bdd (s := s) (m := m) hα hα1 θ hθ
  have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
  have h1 : α * θ ≤ α * D.hi := mul_le_mul_of_nonneg_left hθ.2 hα.le
  have h2 : 0 ≤ α * θ := mul_nonneg hα.le h0
  unfold cw
  rw [abs_le] at h ⊢
  constructor <;> linarith [abs_nonneg m]

lemma setIntegral_Ici_eq_Icc (g : ℝ → ℝ) {x : ℝ} :
    ∫ θ in Ici x, g θ ∂D.law = ∫ θ in Icc x D.hi, g θ ∂D.law := by
  apply setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · apply law_null_of_disjoint
    rw [Set.disjoint_left]
    intro y hy hyI
    exact hy.2 ⟨hy.1, hyI.2⟩
  · rw [diff_eq_empty.2 Icc_subset_Ici_self]; simp

lemma setIntegral_Ici_lo (g : ℝ → ℝ) : ∫ θ in Ici D.lo, g θ ∂D.law = ∫ θ, g θ ∂D.law := by
  rw [setIntegral_Ici_eq_Icc, ← integral_eq_Icc]

section Cert
variable {α η s m : ℝ} {n k : ℕ} {Q U : ℝ → ℝ}

/-- the slack of (ĉIF) at `x` -/
noncomputable def Dfun (D : ValueDist) (n k : ℕ) (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ θ in Ici x, (QE D n k θ - Q θ) ∂D.law

lemma Dfun_nonneg (hadm : Admissible D η n k Q U) {x : ℝ} (hx : x ∈ Icc D.lo D.hi) :
    0 ≤ Dfun D n k Q x := by
  have hQi := Q_integrable hadm.2.1 hadm.1
  have hEi := integrable_of_contOn (D := D) (QE_continuous (D := D) n k).continuousOn
  unfold Dfun
  rw [setIntegral_Ici_eq_Icc, integral_sub hEi.integrableOn hQi.integrableOn, sub_nonneg]
  exact hadm.2.2.1 x hx

lemma Cfun_nonneg (hα : 0 < α) (hα1 : α < 1) (hC : ∫ θ, cw α s m θ ∂D.law = 0) {x : ℝ} :
    0 ≤ ∫ θ in Ici x, cw α s m θ ∂D.law := by
  have hci : Integrable (cw α s m) D.law :=
    integrable_of_bdd (cw_measurable α s m).aestronglyMeasurable _ (cw_bdd hα hα1)
  have hsplit : ∫ θ in Ici x, cw α s m θ ∂D.law = - ∫ θ in Iio x, cw α s m θ ∂D.law := by
    have := integral_add_compl (μ := D.law) (measurableSet_Ici (a := x)) hci
    rw [compl_Ici, hC] at this; linarith
  by_cases hxs : x ≤ s
  · rw [hsplit, setIntegral_eq_zero_of_forall_eq_zero
      (fun θ (hθ : θ ∈ Iio x) => cw_of_lt (lt_of_lt_of_le hθ.out hxs))]
    simp
  push Not at hxs
  have hmono : ∀ θ θ', s ≤ θ → θ ≤ θ' → cw α s m θ ≤ cw α s m θ' := by
    intro θ θ' h1 h2
    rw [cw_of_ge h1, cw_of_ge (h1.trans h2)]
    have : α * θ ≤ α * θ' := mul_le_mul_of_nonneg_left h2 hα.le
    linarith [max_le_max (show m - α * θ' ≤ m - α * θ by linarith) (le_refl (0:ℝ))]
  by_cases hcx : 0 ≤ cw α s m x
  · exact setIntegral_nonneg measurableSet_Ici (fun θ hθ => hcx.trans (hmono x θ hxs.le hθ))
  · push Not at hcx
    rw [hsplit, neg_nonneg]
    apply setIntegral_nonpos measurableSet_Iio
    intro θ hθ
    by_cases hθs : θ < s
    · rw [cw_of_lt hθs]
    · push Not at hθs
      exact (hmono θ x hθs (le_of_lt hθ.out)).trans hcx.le

/-- Pointwise Lagrangian identity. -/
lemma lagr_pointwise (hs : s ∈ Icc D.lo D.hi) {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) (E : ℝ → ℝ) :
    α * θ * Q θ + (1 - α) * U θ =
      Mw α s m θ * E θ + η * (cw α s m θ * (θ - s)) - Mw α s m θ * (E θ - Q θ)
        - (Mw α s m θ - α * θ) * (Q θ - U θ) - Gw η s D.hi U θ * cw α s m θ
        + U s * cw α s m θ := by
  by_cases h : θ < s
  · rw [cw_of_lt h, Gw_of_le hs h.le]
    simp only [Mw, h, if_true]; ring
  · push Not at h
    rw [Gw_of_mem ⟨h, hθ.2⟩]
    unfold cw; ring

end Cert

end SMInfra

-- ==== P1e

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

section Cert
variable {α η s m : ℝ} {n k : ℕ} {Q U : ℝ → ℝ}

/-- The constant of the certificate. -/
noncomputable def Kc (D : ValueDist) (α η s m : ℝ) (n k : ℕ) : ℝ :=
  ∫ θ, Mw α s m θ * QE D n k θ ∂D.law + η * ∫ θ, cw α s m θ * (θ - s) ∂D.law

noncomputable def S1 (D : ValueDist) (α s m : ℝ) (n k : ℕ) (Q : ℝ → ℝ) : ℝ :=
  ∫ θ, Mw α s m θ * (QE D n k θ - Q θ) ∂D.law

noncomputable def S2 (D : ValueDist) (α s m : ℝ) (Q U : ℝ → ℝ) : ℝ :=
  ∫ θ, (Mw α s m θ - α * θ) * (Q θ - U θ) ∂D.law

noncomputable def S3 (D : ValueDist) (α η s m : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ θ, Gw η s D.hi U θ * cw α s m θ ∂D.law

lemma obj_identity (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi)
    (hC : ∫ θ, cw α s m θ ∂D.law = 0) (hadm : Admissible D η n k Q U) :
    obj D α Q U = Kc D α η s m n k - S1 D α s m n k Q - S2 D α s m Q U - S3 D α η s m U := by
  obtain ⟨hQr, hmono, _, hIC⟩ := hadm
  have hEc : ContinuousOn (QE D n k) (Icc D.lo D.hi) := (QE_continuous n k).continuousOn
  have hUc := IC_continuousOn hIC
  obtain ⟨BE, hBE⟩ := bdd_of_contOn hEc
  obtain ⟨BU, hBU⟩ := bdd_of_contOn hUc
  obtain ⟨BG, hBG⟩ := bdd_of_contOn (Gw_cont (D := D) hIC hs).continuousOn
  have hMm := (Mw_measurable α s m).aestronglyMeasurable (μ := D.law)
  have hcm := (cw_measurable α s m).aestronglyMeasurable (μ := D.law)
  have hEm := aesm_of_contOn (D := D) hEc
  have hUm := aesm_of_contOn (D := D) hUc
  have hQm := Q_aesm (D := D) hmono
  have hBM := Mw_bdd (D := D) (s := s) (m := m) hα hα1
  have hBc := cw_bdd (D := D) (s := s) (m := m) hα hα1
  have hA : Integrable (fun θ => Mw α s m θ * QE D n k θ) D.law :=
    integrable_mul_of_bdd hMm hEm _ _ hBM hBE
  have hB : Integrable (fun θ => cw α s m θ * (θ - s)) D.law :=
    integrable_mul_of_bdd hcm (by fun_prop) _ (D.hi + |s|) hBc (fun θ hθ => by
      have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
      rw [abs_le]; constructor <;> linarith [hθ.2, abs_nonneg s, le_abs_self s, neg_abs_le s])
  have hC1 : Integrable (fun θ => Mw α s m θ * (QE D n k θ - Q θ)) D.law :=
    integrable_mul_of_bdd hMm (hEm.sub hQm) _ (BE + 1) hBM (fun θ hθ => by
      have := hQr θ hθ; have := hBE θ hθ
      rw [abs_le] at *; constructor <;> linarith)
  have hD1 : Integrable (fun θ => (Mw α s m θ - α * θ) * (Q θ - U θ)) D.law :=
    integrable_mul_of_bdd (hMm.sub (by fun_prop)) (hQm.sub hUm) (|m| + α * D.hi + 1 + α * D.hi)
      (1 + BU) (fun θ hθ => by
        have := hBM θ hθ
        have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
        have h1 : α * θ ≤ α * D.hi := mul_le_mul_of_nonneg_left hθ.2 hα.le
        have h2 : 0 ≤ α * θ := mul_nonneg hα.le h0
        rw [abs_le] at *; constructor <;> linarith)
      (fun θ hθ => by
        have := hQr θ hθ; have := hBU θ hθ
        rw [abs_le] at *; constructor <;> linarith)
  have hE1 : Integrable (fun θ => Gw η s D.hi U θ * cw α s m θ) D.law :=
    integrable_mul_of_bdd (Gw_cont hIC hs).aestronglyMeasurable hcm _ _ hBG hBc
  have hF1 : Integrable (fun θ => U s * cw α s m θ) D.law :=
    (integrable_of_bdd hcm _ hBc).const_mul _
  unfold obj
  rw [integral_congr_ae ((ae_mem D).mono fun θ hθ =>
    lagr_pointwise (Q := Q) (U := U) (α := α) (η := η) (m := m) hs hθ (QE D n k))]
  have e1 : ∫ θ, (Mw α s m θ * QE D n k θ + η * (cw α s m θ * (θ - s))
        - Mw α s m θ * (QE D n k θ - Q θ) - (Mw α s m θ - α * θ) * (Q θ - U θ)
        - Gw η s D.hi U θ * cw α s m θ + U s * cw α s m θ) ∂D.law =
      ∫ θ, (Mw α s m θ * QE D n k θ + η * (cw α s m θ * (θ - s))
        - Mw α s m θ * (QE D n k θ - Q θ) - (Mw α s m θ - α * θ) * (Q θ - U θ)
        - Gw η s D.hi U θ * cw α s m θ) ∂D.law + ∫ θ, U s * cw α s m θ ∂D.law :=
    integral_add ((((hA.add (hB.const_mul η)).sub hC1).sub hD1).sub hE1) hF1
  have e2 : ∫ θ, (Mw α s m θ * QE D n k θ + η * (cw α s m θ * (θ - s))
        - Mw α s m θ * (QE D n k θ - Q θ) - (Mw α s m θ - α * θ) * (Q θ - U θ)
        - Gw η s D.hi U θ * cw α s m θ) ∂D.law =
      ∫ θ, (Mw α s m θ * QE D n k θ + η * (cw α s m θ * (θ - s))
        - Mw α s m θ * (QE D n k θ - Q θ) - (Mw α s m θ - α * θ) * (Q θ - U θ)) ∂D.law
        - ∫ θ, Gw η s D.hi U θ * cw α s m θ ∂D.law :=
    integral_sub (((hA.add (hB.const_mul η)).sub hC1).sub hD1) hE1
  have e3 : ∫ θ, (Mw α s m θ * QE D n k θ + η * (cw α s m θ * (θ - s))
        - Mw α s m θ * (QE D n k θ - Q θ) - (Mw α s m θ - α * θ) * (Q θ - U θ)) ∂D.law =
      ∫ θ, (Mw α s m θ * QE D n k θ + η * (cw α s m θ * (θ - s))
        - Mw α s m θ * (QE D n k θ - Q θ)) ∂D.law
        - ∫ θ, (Mw α s m θ - α * θ) * (Q θ - U θ) ∂D.law :=
    integral_sub ((hA.add (hB.const_mul η)).sub hC1) hD1
  have e4 : ∫ θ, (Mw α s m θ * QE D n k θ + η * (cw α s m θ * (θ - s))
        - Mw α s m θ * (QE D n k θ - Q θ)) ∂D.law =
      ∫ θ, (Mw α s m θ * QE D n k θ + η * (cw α s m θ * (θ - s))) ∂D.law
        - ∫ θ, Mw α s m θ * (QE D n k θ - Q θ) ∂D.law :=
    integral_sub (hA.add (hB.const_mul η)) hC1
  have e5 : ∫ θ, (Mw α s m θ * QE D n k θ + η * (cw α s m θ * (θ - s))) ∂D.law =
      ∫ θ, Mw α s m θ * QE D n k θ ∂D.law + ∫ θ, η * (cw α s m θ * (θ - s)) ∂D.law :=
    integral_add hA (hB.const_mul η)
  rw [e1, e2, e3, e4, e5, integral_const_mul, integral_const_mul, hC]
  unfold Kc S1 S2 S3
  ring

lemma S2_nonneg (hα1 : α < 1) (hadm : Admissible D η n k Q U) : 0 ≤ S2 D α s m Q U := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_mem D] with θ hθ
  exact mul_nonneg (Mw_sub_nonneg hα1) (by linarith [hadm.2.2.2.2.1 θ hθ])

lemma S1_eq (hα : 0 < α) (hJ : α * s + (1 - α) ≤ m) (hadm : Admissible D η n k Q U) :
    S1 D α s m n k Q = Mw α s m D.lo * Dfun D n k Q D.lo +
      ∫ x in Ioc D.lo D.hi, Dfun D n k Q x ∂(MwS hα.le hJ).measure := by
  have hQi := Q_integrable hadm.2.1 hadm.1
  have hEi := integrable_of_contOn (D := D) (QE_continuous (D := D) n k).continuousOn
  have := stieltjes_fubini (D := D) (MwS hα.le hJ) (hEi.sub hQi)
  unfold S1 Dfun
  rw [setIntegral_Ici_lo]
  exact this

lemma Mw_lo_nonneg (hα : 0 < α) (hα1 : α < 1) : 0 ≤ Mw α s m D.lo := by
  unfold Mw; split_ifs
  · nlinarith [D.lo_nonneg]
  · exact le_trans (mul_nonneg hα.le D.lo_nonneg) (le_max_right _ _)

lemma S1_nonneg (hα : 0 < α) (hα1 : α < 1) (hJ : α * s + (1 - α) ≤ m)
    (hadm : Admissible D η n k Q U) : 0 ≤ S1 D α s m n k Q := by
  rw [S1_eq hα hJ hadm]
  apply add_nonneg
  · exact mul_nonneg (Mw_lo_nonneg hα hα1) (Dfun_nonneg hadm ⟨le_rfl, D.lo_lt_hi.le⟩)
  · exact setIntegral_nonneg measurableSet_Ioc (fun x hx => Dfun_nonneg hadm ⟨hx.1.le, hx.2⟩)

lemma S3_eq (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi) (hIC : ICcond D η Q U) :
    S3 D α η s m U = ∫ x in Ioc D.lo D.hi, (∫ θ in Ici x, cw α s m θ ∂D.law)
      ∂(GwS (D := D) hIC hs).measure := by
  have hci : Integrable (cw α s m) D.law :=
    integrable_of_bdd (cw_measurable α s m).aestronglyMeasurable _ (cw_bdd hα hα1)
  have := stieltjes_fubini (D := D) (GwS hIC hs) hci
  have h0 : (GwS (D := D) hIC hs) D.lo = 0 := Gw_of_le hs hs.1
  unfold S3
  refine this.trans ?_
  rw [h0, zero_mul, zero_add]

lemma S3_nonneg (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi)
    (hC : ∫ θ, cw α s m θ ∂D.law = 0) (hadm : Admissible D η n k Q U) :
    0 ≤ S3 D α η s m U := by
  rw [S3_eq hα hα1 hs hadm.2.2.2]
  exact setIntegral_nonneg measurableSet_Ioc (fun x _ => Cfun_nonneg hα hα1 hC)

lemma cert_le (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi) (hJ : α * s + (1 - α) ≤ m)
    (hC : ∫ θ, cw α s m θ ∂D.law = 0) (hadm : Admissible D η n k Q U) :
    obj D α Q U ≤ Kc D α η s m n k := by
  rw [obj_identity hα hα1 hs hC hadm]
  linarith [S1_nonneg hα hα1 hJ hadm, S2_nonneg (s := s) (m := m) hα1 hadm,
    S3_nonneg hα hα1 hs hC hadm]

end Cert

end SMInfra

-- ==== P1f

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma tail_continuous {g : ℝ → ℝ} (hg : Integrable g D.law) :
    Continuous (fun x => ∫ θ in Ici x, g θ ∂D.law) := by
  have h : ∀ x, ∫ θ in Ici x, g θ ∂D.law = ∫ θ, g θ ∂D.law - ∫ θ in Iic x, g θ ∂D.law := by
    intro x
    have := integral_add_compl (μ := D.law) (measurableSet_Ici (a := x)) hg
    rw [compl_Ici, setIntegral_congr_set (Iio_ae_eq_Iic (μ := D.law))] at this
    linarith
  simp_rw [h]
  exact continuous_const.sub (primitive_continuous hg)

lemma tail_hi (g : ℝ → ℝ) : ∫ θ in Ici D.hi, g θ ∂D.law = 0 := by
  rw [setIntegral_Ici_eq_Icc, Icc_self]
  exact setIntegral_measure_zero _ (measure_singleton _)

lemma tail_sub {g : ℝ → ℝ} (hg : Integrable g D.law) {x y : ℝ} (hxy : x ≤ y) :
    ∫ θ in Ici x, g θ ∂D.law - ∫ θ in Ici y, g θ ∂D.law = ∫ θ in Ico x y, g θ ∂D.law := by
  have := setIntegral_union (μ := D.law) (f := g) (s := Ico x y) (t := Ici y)
    (Set.disjoint_left.2 fun z hz hz' => absurd hz'.out (not_le.2 hz.2)) measurableSet_Ici
    hg.integrableOn hg.integrableOn
  rw [Ico_union_Ici_eq_Ici hxy] at this
  rw [this]; ring

lemma law_Ico_pos {a b : ℝ} (ha : D.lo ≤ a) (hab : a < b) (hb : b ≤ D.hi) : 0 < D.law (Ico a b) := by
  rw [measure_congr (Ico_ae_eq_Icc (μ := D.law))]
  exact law_Icc_pos ha hab hb

section Gap
variable {Q V : ℝ → ℝ}

lemma gap_right (hmono : MonotoneOn Q (Icc D.lo D.hi)) (hV : ContinuousOn V (Icc D.lo D.hi))
    {a b θ0 : ℝ} (ha : D.lo ≤ a) (hb : b ≤ D.hi) (hθ0 : θ0 ∈ Ioo a b) (h : V θ0 < Q θ0) :
    ∃ y, θ0 < y ∧ y < b ∧ ∀ θ ∈ Icc θ0 y, V θ + (Q θ0 - V θ0) / 2 ≤ Q θ := by
  have hθI : θ0 ∈ Icc D.lo D.hi := ⟨ha.trans hθ0.1.le, hθ0.2.le.trans hb⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hV θ0 hθI) ((Q θ0 - V θ0) / 2)
    (by linarith)
  refine ⟨min (θ0 + δ / 2) ((θ0 + b) / 2), lt_min (by linarith) (by linarith [hθ0.2]),
    (min_le_right _ _).trans_lt (by linarith [hθ0.2]), fun θ hθ => ?_⟩
  have hθb : θ ≤ (θ0 + b) / 2 := hθ.2.trans (min_le_right _ _)
  have hθI' : θ ∈ Icc D.lo D.hi := ⟨hθI.1.trans hθ.1, by linarith [hθ0.2]⟩
  have hd : dist θ θ0 < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2.trans (min_le_left _ _)]
  have h1 := hball hθI' hd
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := hmono hθI hθI' hθ.1
  linarith [h1.2]

lemma gap_left (hmono : MonotoneOn Q (Icc D.lo D.hi)) (hV : ContinuousOn V (Icc D.lo D.hi))
    {a b θ0 : ℝ} (ha : D.lo ≤ a) (hb : b ≤ D.hi) (hθ0 : θ0 ∈ Ioo a b) (h : Q θ0 < V θ0) :
    ∃ x, a < x ∧ x < θ0 ∧ ∀ θ ∈ Icc x θ0, Q θ + (V θ0 - Q θ0) / 2 ≤ V θ := by
  have hθI : θ0 ∈ Icc D.lo D.hi := ⟨ha.trans hθ0.1.le, hθ0.2.le.trans hb⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hV θ0 hθI) ((V θ0 - Q θ0) / 2)
    (by linarith)
  refine ⟨max (θ0 - δ / 2) ((θ0 + a) / 2), lt_max_iff.2 (Or.inr (by linarith [hθ0.1])),
    max_lt (by linarith) (by linarith [hθ0.1]), fun θ hθ => ?_⟩
  have hθa : (θ0 + a) / 2 ≤ θ := (le_max_right _ _).trans hθ.1
  have hθI' : θ ∈ Icc D.lo D.hi := ⟨by linarith [hθ0.1], hθ.2.trans hθI.2⟩
  have hd : dist θ θ0 < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.2, (le_max_left _ _).trans hθ.1]
  have h1 := hball hθI' hd
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := hmono hθI' hθI hθ.2
  linarith [h1.1]

lemma ae_eq_to_eq (hmono : MonotoneOn Q (Icc D.lo D.hi)) (hV : ContinuousOn V (Icc D.lo D.hi))
    {a b : ℝ} (ha : D.lo ≤ a) (hb : b ≤ D.hi)
    (h : ∀ᵐ θ ∂D.law, θ ∈ Ioo a b → Q θ = V θ) : ∀ θ ∈ Ioo a b, Q θ = V θ := by
  intro θ0 hθ0
  rw [ae_iff] at h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hax, hxθ, hx⟩ := gap_left hmono hV ha hb hθ0 hlt
    have hpos := law_Icc_pos (D := D) (ha.trans hax.le) hxθ (hθ0.2.le.trans hb)
    refine absurd (measure_mono_null ?_ h) hpos.ne'
    intro θ hθ
    simp only [mem_ofPred_eq, _root_.not_imp]
    exact ⟨⟨hax.trans_le hθ.1, hθ.2.trans_lt hθ0.2⟩, fun he => by
      have := hx θ hθ; rw [he] at this; linarith⟩
  · obtain ⟨y, hθy, hyb, hy⟩ := gap_right hmono hV ha hb hθ0 hgt
    have hpos := law_Icc_pos (D := D) (ha.trans hθ0.1.le) hθy (hyb.le.trans hb)
    refine absurd (measure_mono_null ?_ h) hpos.ne'
    intro θ hθ
    simp only [mem_ofPred_eq, _root_.not_imp]
    exact ⟨⟨hθ0.1.trans_le hθ.1, hθ.2.trans_lt hyb⟩, fun he => by
      have := hy θ hθ; rw [he] at this; linarith⟩

lemma dfun_zero_to_eq {n k : ℕ} (hmono : MonotoneOn Q (Icc D.lo D.hi))
    (hQ : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ ∧ Q θ ≤ 1)
    {a b : ℝ} (ha : D.lo ≤ a) (hb : b ≤ D.hi)
    (hD : ∀ x ∈ Icc a b, Dfun D n k Q x = 0) : ∀ θ ∈ Ioo a b, Q θ = QE D n k θ := by
  have hEc : ContinuousOn (QE D n k) (Icc D.lo D.hi) := (QE_continuous n k).continuousOn
  have hQi := Q_integrable hmono hQ
  have hEi := integrable_of_contOn (D := D) hEc
  have hint : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ∫ θ in Ico x y, (QE D n k θ - Q θ) ∂D.law = 0 := by
    intro x y hx hxy hy
    have ht := tail_sub (g := fun θ => QE D n k θ - Q θ) (hEi.sub hQi) hxy
    rw [← ht]
    have h1 := hD x ⟨hx, hxy.trans hy⟩
    have h2 := hD y ⟨hx.trans hxy, hy⟩
    unfold Dfun at h1 h2
    rw [h1, h2, sub_zero]
  intro θ0 hθ0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hax, hxθ, hx⟩ := gap_left hmono hEc ha hb hθ0 hlt
    set ε := (QE D n k θ0 - Q θ0) / 2
    have hle : ε * (D.law (Ico x θ0)).toReal ≤ ∫ θ in Ico x θ0, (QE D n k θ - Q θ) ∂D.law := by
      have := setIntegral_mono_on (μ := D.law) (f := fun _ => ε) (g := fun θ => QE D n k θ - Q θ)
        (s := Ico x θ0) (integrableOn_const (by simp)) (hEi.sub hQi).integrableOn
        measurableSet_Ico (fun θ hθ => by have := hx θ ⟨hθ.1, hθ.2.le⟩; linarith)
      rw [setIntegral_const, smul_eq_mul] at this
      rw [Measure.real] at this; linarith
    rw [hint x θ0 hax.le hxθ.le hθ0.2.le] at hle
    have hpos := law_Ico_pos (D := D) (ha.trans hax.le) hxθ (hθ0.2.le.trans hb)
    have : 0 < (D.law (Ico x θ0)).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have : 0 < ε := by simp only [ε]; linarith
    nlinarith
  · obtain ⟨y, hθy, hyb, hy⟩ := gap_right hmono hEc ha hb hθ0 hgt
    set ε := (Q θ0 - QE D n k θ0) / 2
    have hle : ∫ θ in Ico θ0 y, (QE D n k θ - Q θ) ∂D.law ≤ -ε * (D.law (Ico θ0 y)).toReal := by
      have := setIntegral_mono_on (μ := D.law) (g := fun _ => -ε) (f := fun θ => QE D n k θ - Q θ)
        (s := Ico θ0 y) (hEi.sub hQi).integrableOn (integrableOn_const (by simp))
        measurableSet_Ico (fun θ hθ => by have := hy θ ⟨hθ.1, hθ.2.le⟩; linarith)
      rw [setIntegral_const, smul_eq_mul] at this
      rw [Measure.real] at this; linarith
    rw [hint θ0 y hθ0.1.le hθy.le hyb.le] at hle
    have hpos := law_Ico_pos (D := D) (ha.trans hθ0.1.le) hθy (hyb.le.trans hb)
    have : 0 < (D.law (Ico θ0 y)).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have : 0 < ε := by simp only [ε]; linarith
    nlinarith

end Gap

lemma stj_bound (W : StieltjesFunction ℝ) {H : ℝ → ℝ} (hHc : Continuous H)
    (hH0 : ∀ x ∈ Ioc D.lo D.hi, 0 ≤ H x) (h0 : ∫ x in Ioc D.lo D.hi, H x ∂W.measure = 0)
    {x y c0 : ℝ} (hx : D.lo ≤ x) (hxy : x ≤ y) (hy : y ≤ D.hi)
    (hc : ∀ θ ∈ Ioc x y, c0 ≤ H θ) : c0 * (W y - W x) ≤ 0 := by
  have hint : IntegrableOn H (Ioc D.lo D.hi) W.measure :=
    hHc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h1 : ∫ θ in Ioc x y, H θ ∂W.measure ≤ 0 := by
    rw [← h0]
    exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioc hH0)
      (Ioc_subset_Ioc hx hy).eventuallyLE
  have h2 : ∫ θ in Ioc x y, c0 ∂W.measure ≤ ∫ θ in Ioc x y, H θ ∂W.measure :=
    setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hint.mono_set (Ioc_subset_Ioc hx hy)) measurableSet_Ioc hc
  rw [setIntegral_const, smul_eq_mul, Measure.real, W.measure_Ioc,
    ENNReal.toReal_ofReal (by linarith [W.mono hxy])] at h2
  linarith

end SMInfra

-- ==== P1g

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma zero_on_Icc_of_Ioo {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, g x = 0) : ∀ x ∈ Icc a b, g x = 0 := by
  have : EqOn g (fun _ => (0 : ℝ)) (Ioo a b) := h
  have h2 := this.closure hg continuous_const
  rw [closure_Ioo hab.ne] at h2
  exact h2

section Cert
variable {α η s m : ℝ} {n k : ℕ} {Q U : ℝ → ℝ}

lemma cw_mono (hα : 0 < α) {θ θ' : ℝ} (h1 : s ≤ θ) (h2 : θ ≤ θ') :
    cw α s m θ ≤ cw α s m θ' := by
  rw [cw_of_ge h1, cw_of_ge (h1.trans h2)]
  have : α * θ ≤ α * θ' := mul_le_mul_of_nonneg_left h2 hα.le
  linarith [max_le_max (show m - α * θ' ≤ m - α * θ by linarith) (le_refl (0:ℝ))]

lemma Cpos (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi)
    (hC : ∫ θ, cw α s m θ ∂D.law = 0) {x : ℝ} (hx : x ∈ Ioo s D.hi) :
    0 < ∫ θ in Ici x, cw α s m θ ∂D.law := by
  have hci : Integrable (cw α s m) D.law :=
    integrable_of_bdd (cw_measurable α s m).aestronglyMeasurable _ (cw_bdd hα hα1)
  have hs0 : ∫ θ in Ici s, cw α s m θ ∂D.law = 0 := by
    have := integral_add_compl (μ := D.law) (measurableSet_Ici (a := s)) hci
    rw [compl_Ici, hC, setIntegral_eq_zero_of_forall_eq_zero
      (fun θ (hθ : θ ∈ Iio s) => cw_of_lt hθ.out)] at this
    linarith
  have hsplit := tail_sub hci hx.1.le
  rw [hs0] at hsplit
  by_cases hcx : 0 ≤ cw α s m x
  · set x' := (x + D.hi) / 2
    have hxx' : x < x' := by simp only [x']; linarith [hx.2]
    have hx'h : x' < D.hi := by simp only [x']; linarith [hx.2]
    have hcx' : 0 < cw α s m x' := by
      rw [cw_of_ge (hx.1.le.trans hxx'.le)]
      rw [cw_of_ge hx.1.le] at hcx
      by_cases hm : m - α * x' ≤ 0
      · rw [max_eq_right hm]; linarith
      · push Not at hm
        have : α * x < α * x' := mul_lt_mul_of_pos_left hxx' hα
        rw [max_eq_left hm.le]
        rw [max_eq_left (by linarith)] at hcx
        linarith
    have h1 := tail_sub hci hxx'.le
    have h2 : 0 ≤ ∫ θ in Ico x x', cw α s m θ ∂D.law :=
      setIntegral_nonneg measurableSet_Ico (fun θ hθ => hcx.trans (cw_mono hα hx.1.le hθ.1))
    have h3 : cw α s m x' * (D.law (Ici x')).toReal ≤ ∫ θ in Ici x', cw α s m θ ∂D.law := by
      have := setIntegral_mono_on (μ := D.law) (f := fun _ => cw α s m x') (g := cw α s m)
        (s := Ici x') (integrableOn_const (by simp)) hci.integrableOn measurableSet_Ici
        (fun θ hθ => cw_mono hα (hx.1.le.trans hxx'.le) hθ.out)
      rw [setIntegral_const, smul_eq_mul, Measure.real] at this; linarith
    have hpos : 0 < D.law (Ici x') :=
      lt_of_lt_of_le (law_Icc_pos (D := D) (hs.1.trans (hx.1.le.trans hxx'.le)) hx'h le_rfl)
        (measure_mono Icc_subset_Ici_self)
    have : 0 < (D.law (Ici x')).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have : 0 < cw α s m x' * (D.law (Ici x')).toReal := mul_pos hcx' this
    linarith
  · push Not at hcx
    have h3 : ∫ θ in Ico s x, cw α s m θ ∂D.law ≤ cw α s m x * (D.law (Ico s x)).toReal := by
      have := setIntegral_mono_on (μ := D.law) (g := fun _ => cw α s m x) (f := cw α s m)
        (s := Ico s x) hci.integrableOn (integrableOn_const (by simp)) measurableSet_Ico
        (fun θ hθ => cw_mono hα hθ.1 hθ.2.le)
      rw [setIntegral_const, smul_eq_mul, Measure.real] at this; linarith
    have hpos := law_Ico_pos (D := D) hs.1 hx.1 hx.2.le
    have : 0 < (D.law (Ico s x)).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have : cw α s m x * (D.law (Ico s x)).toReal < 0 := mul_neg_of_neg_of_pos hcx this
    linarith

lemma cert_eq (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi) (hJ : α * s + (1 - α) ≤ m)
    (hm : 0 < m) (hC : ∫ θ, cw α s m θ ∂D.law = 0) (hadm : Admissible D η n k Q U)
    (heq : Kc D α η s m n k ≤ obj D α Q U) :
    (∀ x ∈ Icc D.lo s, Dfun D n k Q x = 0) ∧
    (∀ x ∈ Icc D.lo D.hi, s ≤ x → m ≤ α * x → Dfun D n k Q x = 0) ∧
    (∀ᵐ θ ∂D.law, θ ∈ Icc D.lo D.hi → (θ < s ∨ α * θ < m) → Q θ = U θ) ∧
    (∀ θ ∈ Icc s D.hi, U θ = U s + η * (θ - s)) := by
  have hid := obj_identity hα hα1 hs hC hadm
  have h1 := S1_nonneg hα hα1 hJ hadm
  have h2 := S2_nonneg (s := s) (m := m) hα1 hadm
  have h3 := S3_nonneg hα hα1 hs hC hadm
  have hS1 : S1 D α s m n k Q = 0 := by linarith
  have hS2 : S2 D α s m Q U = 0 := by linarith
  have hS3 : S3 D α η s m U = 0 := by linarith
  obtain ⟨hQr, hmono, _, hIC⟩ := hadm
  have hQi := Q_integrable hmono hQr
  have hEi := integrable_of_contOn (D := D) (QE_continuous (D := D) n k).continuousOn
  have hDc : Continuous (Dfun D n k Q) := tail_continuous (hEi.sub hQi)
  have hD0 : ∀ x ∈ Ioc D.lo D.hi, 0 ≤ Dfun D n k Q x :=
    fun x hx => Dfun_nonneg ⟨hQr, hmono, ‹_›, hIC⟩ ⟨hx.1.le, hx.2⟩
  -- S1 = 0
  rw [S1_eq hα hJ ⟨hQr, hmono, ‹_›, hIC⟩] at hS1
  have hDlo0 := Dfun_nonneg (D := D) ⟨hQr, hmono, ‹_›, hIC⟩ ⟨le_rfl, D.lo_lt_hi.le⟩
  have hI0 : 0 ≤ ∫ x in Ioc D.lo D.hi, Dfun D n k Q x ∂(MwS hα.le hJ).measure :=
    setIntegral_nonneg measurableSet_Ioc hD0
  have hMlo : 0 < Mw α s m D.lo := by
    unfold Mw; split_ifs
    · nlinarith [D.lo_nonneg]
    · exact lt_of_lt_of_le hm (le_max_left _ _)
  have hI : ∫ x in Ioc D.lo D.hi, Dfun D n k Q x ∂(MwS hα.le hJ).measure = 0 := by
    nlinarith [mul_nonneg hMlo.le hDlo0]
  have hDlo : Dfun D n k Q D.lo = 0 := by
    have : Mw α s m D.lo * Dfun D n k Q D.lo = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  -- generic: positive density region forces Dfun = 0
  have key : ∀ x0 ∈ Ioo D.lo D.hi, ∀ x1, x1 < x0 → D.lo ≤ x1 →
      (∀ x ∈ Ioo x1 x0, Mw α s m x0 - Mw α s m x = α * (x0 - x)) → Dfun D n k Q x0 = 0 := by
    intro x0 hx0 x1 hx1 hlo1 hlin
    by_contra hne
    have hpos : 0 < Dfun D n k Q x0 := lt_of_le_of_ne (hD0 x0 ⟨hx0.1, hx0.2.le⟩) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hDc x0 (Dfun D n k Q x0 / 2) (by linarith)
    set x := max x1 (x0 - δ / 2)
    have hxx0 : x < x0 := max_lt hx1 (by linarith)
    have hc : ∀ θ ∈ Ioc x x0, Dfun D n k Q x0 / 2 ≤ Dfun D n k Q θ := by
      intro θ hθ
      have hd : dist θ x0 < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hθ.2, (le_max_right x1 (x0 - δ / 2)).trans_lt hθ.1]
      have := hball θ hd
      rw [Real.dist_eq, abs_lt] at this; linarith
    have hb := stj_bound (D := D) (MwS hα.le hJ) hDc hD0 hI (hlo1.trans (le_max_left _ _))
      hxx0.le hx0.2.le hc
    have hmid : x ∈ Ioo x1 x0 ∨ x = x1 := by
      rcases eq_or_lt_of_le (le_max_left x1 (x0 - δ / 2)) with h | h
      · exact Or.inr h.symm
      · exact Or.inl ⟨h, hxx0⟩
    have hW : (MwS hα.le hJ) x0 - (MwS hα.le hJ) x = α * (x0 - x) := by
      show Mw α s m x0 - Mw α s m x = α * (x0 - x)
      rcases hmid with h | h
      · exact hlin x h
      · -- x = x1: use continuity-free argument via a point in between
        have hm1 := hlin ((x + x0) / 2) ⟨by rw [h]; linarith, by linarith⟩
        have hm2 : Mw α s m ((x + x0) / 2) - Mw α s m x = α * ((x + x0) / 2 - x) := by
          -- Mw is affine with slope α on [x, x0] up to a possible jump; use monotonicity bounds
          have hmono' := Mw_mono (s := s) (m := m) hα.le hJ
          have hA : Mw α s m x ≤ Mw α s m ((x + x0) / 2) := hmono' (by linarith)
          -- right continuity at x of Mw and affinity on (x, x0) give the value
          have hrc : ContinuousWithinAt (Mw α s m) (Ici x) x := Mw_rightCont x
          have hlim : Tendsto (fun y => Mw α s m x0 - α * (x0 - y)) (𝓝[>] x)
              (𝓝 (Mw α s m x0 - α * (x0 - x))) := by
            apply Tendsto.mono_left _ nhdsWithin_le_nhds
            exact ((continuous_const.sub (continuous_const.mul
              (continuous_const.sub continuous_id))).tendsto x)
          have hev : (fun y => Mw α s m x0 - α * (x0 - y)) =ᶠ[𝓝[>] x] Mw α s m := by
            filter_upwards [Ioo_mem_nhdsGT hxx0] with y hy
            have := hlin y ⟨by rw [← h]; exact hy.1, hy.2⟩
            linarith
          have hlim2 : Tendsto (Mw α s m) (𝓝[>] x) (𝓝 (Mw α s m x)) :=
            (hrc.mono Ioi_subset_Ici_self).tendsto
          have := tendsto_nhds_unique (hlim.congr' hev) hlim2
          have hm3 := hlin ((x + x0) / 2) ⟨by rw [← h]; linarith, by linarith⟩
          linarith
        linarith
    rw [hW] at hb
    have : 0 < Dfun D n k Q x0 / 2 * (α * (x0 - x)) :=
      mul_pos (by linarith) (mul_pos hα (by linarith))
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Dfun = 0 on [lo, s]
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | hlo
    · rw [← h]; exact hDlo
    · have hlos : D.lo < s := hlo.trans_le hx.2
      have hzero : ∀ x0 ∈ Ioo D.lo s, Dfun D n k Q x0 = 0 := by
        intro x0 hx0
        refine key x0 ⟨hx0.1, hx0.2.trans_le hs.2⟩ D.lo hx0.1 le_rfl (fun y hy => ?_)
        have hy' : y < s := hy.2.trans hx0.2
        simp only [Mw, hy', hx0.2, if_true]; ring
      exact zero_on_Icc_of_Ioo hDc hlos hzero x hx
  · intro x hx hsx hmx
    rcases eq_or_lt_of_le hx.2 with h | hxhi
    · rw [h]; exact tail_hi _
    · have hzero : ∀ x0 ∈ Ioo x D.hi, Dfun D n k Q x0 = 0 := by
        intro x0 hx0
        refine key x0 ⟨hx.1.trans_lt hx0.1, hx0.2⟩ x hx0.1 hx.1 (fun y hy => ?_)
        have hy1 : ¬ y < s := not_lt.2 (hsx.trans hy.1.le)
        have hy2 : ¬ x0 < s := not_lt.2 (hsx.trans hx0.1.le)
        have hay : m ≤ α * y := hmx.trans (mul_le_mul_of_nonneg_left hy.1.le hα.le)
        have hax : m ≤ α * x0 := hmx.trans (mul_le_mul_of_nonneg_left hx0.1.le hα.le)
        simp only [Mw, hy1, hy2, if_false, max_eq_right hay, max_eq_right hax]; ring
      exact zero_on_Icc_of_Ioo hDc hxhi hzero x ⟨le_rfl, hxhi.le⟩
  · -- S2 = 0
    have hS2i : Integrable (fun θ => (Mw α s m θ - α * θ) * (Q θ - U θ)) D.law := by
      by_contra hni
      unfold S2 at hS2
      have := integral_undef hni
      -- if not integrable the integral is 0 anyway; derive integrability from bounds instead
      exact hni (integrable_mul_of_bdd
        (((Mw_measurable α s m).aestronglyMeasurable).sub (by fun_prop))
        ((Q_aesm hmono).sub (aesm_of_contOn (IC_continuousOn hIC)))
        (|m| + α * D.hi + 1 + α * D.hi)
        (1 + (Classical.choose (bdd_of_contOn (D := D) (IC_continuousOn hIC))))
        (fun θ hθ => by
          have := Mw_bdd (D := D) (s := s) (m := m) hα hα1 θ hθ
          have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
          have h1 : α * θ ≤ α * D.hi := mul_le_mul_of_nonneg_left hθ.2 hα.le
          have h2 : 0 ≤ α * θ := mul_nonneg hα.le h0
          rw [abs_le] at *; constructor <;> linarith)
        (fun θ hθ => by
          have := hQr θ hθ
          have := Classical.choose_spec (bdd_of_contOn (D := D) (IC_continuousOn hIC)) θ hθ
          rw [abs_le] at *; constructor <;> linarith))
    unfold S2 at hS2
    have hae := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [ae_mem D] with θ hθ
      exact mul_nonneg (Mw_sub_nonneg hα1) (by linarith [hIC.2.1 θ hθ])) hS2i).1 hS2
    filter_upwards [hae] with θ hθ hθI hcase
    have hpos : 0 < Mw α s m θ - α * θ := by
      rcases hcase with h | h
      · simp only [Mw, h, if_true]; linarith
      · unfold Mw; split_ifs
        · linarith
        · linarith [le_max_left m (α * θ)]
    have := hθ
    simp only [Pi.zero_apply] at this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · -- S3 = 0
    rw [S3_eq hα hα1 hs hIC] at hS3
    have hci : Integrable (cw α s m) D.law :=
      integrable_of_bdd (cw_measurable α s m).aestronglyMeasurable _ (cw_bdd hα hα1)
    have hCc : Continuous (fun x => ∫ θ in Ici x, cw α s m θ ∂D.law) := tail_continuous hci
    have hG0 : ∀ θ ∈ Icc s D.hi, Gw η s D.hi U θ = 0 := by
      rcases eq_or_lt_of_le hs.2 with hsh | hsh
      · intro θ hθ
        have : θ = s := le_antisymm (hθ.2.trans hsh.ge) hθ.1
        rw [this]; exact Gw_of_le hs le_rfl
      have hconst : ∀ x ∈ Ioo s D.hi, ∀ y ∈ Ioo s D.hi, x ≤ y →
          Gw η s D.hi U y = Gw η s D.hi U x := by
        intro x hx y hy hxy
        obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxy)
          hCc.continuousOn
        have hzI : z ∈ Ioo s D.hi := ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
        have hc0 := Cpos hα hα1 hs hC hzI
        have hb := stj_bound (D := D) (GwS hIC hs) hCc (fun x _ => Cfun_nonneg hα hα1 hC) hS3
          (hs.1.trans hx.1.le) hxy hy.2.le
          (fun θ hθ => hzmin ⟨hθ.1.le, hθ.2⟩)
        have hmono := Gw_mono (D := D) hIC hs hxy
        have : (GwS hIC hs) y - (GwS hIC hs) x ≤ 0 := by
          by_contra hne; push Not at hne
          have := mul_pos hc0 hne; linarith
        change Gw η s D.hi U y - Gw η s D.hi U x ≤ 0 at this
        linarith
      set θm := (s + D.hi) / 2
      have hθm : θm ∈ Ioo s D.hi := ⟨by simp only [θm]; linarith, by simp only [θm]; linarith⟩
      have hzero : ∀ x ∈ Ioo s D.hi, Gw η s D.hi U x - Gw η s D.hi U θm = 0 := by
        intro x hx
        rcases le_total x θm with h | h
        · rw [hconst x hx θm hθm h]; ring
        · rw [hconst θm hθm x hx h]; ring
      have hall := zero_on_Icc_of_Ioo ((Gw_cont hIC hs).sub continuous_const) hsh hzero
      have hsθ := hall s ⟨le_rfl, hs.2⟩
      simp only [Pi.sub_apply] at hsθ
      rw [Gw_of_le hs le_rfl] at hsθ
      intro θ hθ
      have := hall θ hθ
      simp only [Pi.sub_apply] at this
      linarith
    intro θ hθ
    have := hG0 θ hθ
    rw [Gw_of_mem hθ] at this
    linarith

end Cert

end SMInfra

-- ==== P1h

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma convex_three {E : ℝ → ℝ} (hconv : ConvexOn ℝ (Icc D.lo D.hi) E) {x z y : ℝ}
    (hx : x ∈ Icc D.lo D.hi) (hy : y ∈ Icc D.lo D.hi) (hxz : x ≤ z) (hzy : z ≤ y) :
    (y - x) * E z ≤ (y - z) * E x + (z - x) * E y := by
  rcases eq_or_lt_of_le (hxz.trans hzy) with hxy | hxy
  · have : z = x := le_antisymm (hzy.trans hxy.ge) hxz
    subst this; rw [← hxy]; simp
  · have hyx : 0 < y - x := by linarith
    have ha : 0 ≤ (y - z) / (y - x) := div_nonneg (by linarith) hyx.le
    have hb : 0 ≤ (z - x) / (y - x) := div_nonneg (by linarith) hyx.le
    have hab : (y - z) / (y - x) + (z - x) / (y - x) = 1 := by field_simp; ring
    have := hconv.2 hx hy ha hb hab
    have hz : (y - z) / (y - x) * x + (z - x) / (y - x) * y = z := by field_simp; ring
    simp only [smul_eq_mul] at this
    rw [hz] at this
    calc (y - x) * E z ≤ (y - x) * ((y - z) / (y - x) * E x + (z - x) / (y - x) * E y) :=
          mul_le_mul_of_nonneg_left this hyx.le
      _ = (y - z) * E x + (z - x) * E y := by field_simp

lemma setIntegral_Icc_pos_of_cont {h : ℝ → ℝ} {a b : ℝ} (ha : D.lo ≤ a) (hab : a < b)
    (hb : b ≤ D.hi) (hc : Continuous h) (h0 : ∀ θ ∈ Icc a b, 0 ≤ h θ) {θ0 : ℝ}
    (hθ0 : θ0 ∈ Icc a b) (hpos : 0 < h θ0) : 0 < ∫ θ in Icc a b, h θ ∂D.law := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hc θ0 (h θ0 / 2) (by linarith)
  set c := max a (θ0 - δ / 2)
  set d := min b (θ0 + δ / 2)
  have hcd : c < d := by
    simp only [c, d, max_lt_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hθ0.1, hθ0.2]
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hint : Integrable h D.law := integrable_of_contOn hc.continuousOn
  have h1 : ∫ θ in Icc c d, h θ ∂D.law ≤ ∫ θ in Icc a b, h θ ∂D.law :=
    setIntegral_mono_set hint.integrableOn (ae_restrict_of_forall_mem measurableSet_Icc h0)
      (Icc_subset_Icc hac hdb).eventuallyLE
  have h2 : h θ0 / 2 * (D.law (Icc c d)).toReal ≤ ∫ θ in Icc c d, h θ ∂D.law := by
    have := setIntegral_mono_on (μ := D.law) (f := fun _ => h θ0 / 2) (g := h) (s := Icc c d)
      (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc (fun θ hθ => by
        have hd : dist θ θ0 < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [(le_max_right a (θ0 - δ / 2)).trans hθ.1,
            hθ.2.trans (min_le_right b (θ0 + δ / 2))]
        have := hball θ hd
        rw [Real.dist_eq, abs_lt] at this; linarith)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at this; linarith
  have hpos' := law_Icc_pos (D := D) (ha.trans hac) hcd (hdb.trans hb)
  have : 0 < (D.law (Icc c d)).toReal := ENNReal.toReal_pos hpos'.ne' (measure_ne_top _ _)
  have : 0 < h θ0 / 2 * (D.law (Icc c d)).toReal := mul_pos (by linarith) this
  linarith

lemma ae_mem_Ico : ∀ᵐ θ ∂D.law, θ ∈ Ico D.lo D.hi := by
  have h1 : D.law (Icc D.lo D.hi)ᶜ = 0 := law_compl D
  have h2 : D.law {D.hi} = 0 := measure_singleton _
  rw [ae_iff]
  refine measure_mono_null (fun θ hθ => ?_) (measure_union_null h1 h2)
  simp only [mem_ofPred_eq] at hθ
  by_cases h : θ ∈ Icc D.lo D.hi
  · right; exact le_antisymm h.2 (not_lt.1 fun hlt => hθ ⟨h.1, hlt⟩)
  · left; exact h

/-! ## The candidate contest -/

noncomputable def lineC (D : ValueDist) (n k : ℕ) (η s q θ : ℝ) : ℝ :=
  QE D n k s + q + η * (θ - s)

noncomputable def Qc (D : ValueDist) (n k : ℕ) (η s q t θ : ℝ) : ℝ :=
  if θ < s then QE D n k θ else if θ < t then lineC D n k η s q θ else QE D n k θ

noncomputable def Uc (D : ValueDist) (n k : ℕ) (η s q θ : ℝ) : ℝ :=
  if θ < s then QE D n k θ else lineC D n k η s q θ

section Cand
variable {n k : ℕ} {η s q t : ℝ}

lemma lineC_cont : Continuous (lineC D n k η s q) := by unfold lineC; fun_prop

lemma g_conv (hconv : ConvexOn ℝ (Icc D.lo D.hi) (QE D n k)) {x z y : ℝ}
    (hx : x ∈ Icc D.lo D.hi) (hy : y ∈ Icc D.lo D.hi) (hxz : x ≤ z) (hzy : z ≤ y) :
    (y - x) * (QE D n k z - lineC D n k η s q z) ≤
      (y - z) * (QE D n k x - lineC D n k η s q x) + (z - x) * (QE D n k y - lineC D n k η s q y) := by
  have := convex_three hconv hx hy hxz hzy
  unfold lineC; nlinarith

/-- standing hypotheses on the candidate -/
structure CandHyp (D : ValueDist) (n k : ℕ) (η s q t : ℝ) : Prop where
  hk : 1 ≤ k
  hkn : k < n
  hη : 0 < η
  hconv : ConvexOn ℝ (Icc D.lo D.hi) (QE D n k)
  hs : D.lo ≤ s
  hst : s ≤ t
  ht : t ≤ D.hi
  hq : 0 ≤ q
  hq0 : q = 0 ∨ s = D.lo
  hst' : s < t ∨ s = D.hi
  hlip : ∀ x y, D.lo ≤ x → x ≤ y → y ≤ s → QE D n k y - QE D n k x ≤ η * (y - x)
  hMB : ∫ θ in Icc s t, (QE D n k θ - lineC D n k η s q θ) ∂D.law = 0

variable (H : CandHyp D n k η s q t)
include H

lemma cand_gs : QE D n k s - lineC D n k η s q s = -q := by unfold lineC; ring

lemma cand_gt (hst : s < t) : 0 ≤ QE D n k t - lineC D n k η s q t := by
  by_contra hneg
  push Not at hneg
  have hsI : s ∈ Icc D.lo D.hi := ⟨H.hs, hst.le.trans H.ht⟩
  have htI : t ∈ Icc D.lo D.hi := ⟨H.hs.trans hst.le, H.ht⟩
  have hle : ∀ θ ∈ Icc s t, 0 ≤ -(QE D n k θ - lineC D n k η s q θ) := by
    intro θ hθ
    have := g_conv (η := η) (s := s) (q := q) H.hconv hsI htI hθ.1 hθ.2
    rw [cand_gs H] at this
    have h1 : 0 ≤ t - θ := by linarith [hθ.2]
    have h2 : 0 ≤ θ - s := by linarith [hθ.1]
    have : (t - θ) * -q + (θ - s) * (QE D n k t - lineC D n k η s q t) ≤ 0 := by
      nlinarith [H.hq]
    nlinarith
  have hpos := setIntegral_Icc_pos_of_cont (D := D)
    (h := fun θ => -(QE D n k θ - lineC D n k η s q θ)) H.hs hst H.ht
    (((QE_continuous n k).sub lineC_cont).neg) hle ⟨hst.le, le_rfl⟩ (by linarith)
  have hint : ∫ θ in Icc s t, -(QE D n k θ - lineC D n k η s q θ) ∂D.law = 0 := by
    rw [integral_neg, H.hMB, neg_zero]
  linarith

lemma cand_g_after (hst : s < t) {θ : ℝ} (hθ : θ ∈ Icc t D.hi) :
    0 ≤ QE D n k θ - lineC D n k η s q θ := by
  have hsI : s ∈ Icc D.lo D.hi := ⟨H.hs, hst.le.trans H.ht⟩
  have hθI : θ ∈ Icc D.lo D.hi := ⟨H.hs.trans (hst.le.trans hθ.1), hθ.2⟩
  have := g_conv (η := η) (s := s) (q := q) H.hconv hsI hθI hst.le hθ.1
  rw [cand_gs H] at this
  have hgt := cand_gt H hst
  have h1 : 0 < θ - s := by linarith [hθ.1]
  nlinarith [H.hq, hθ.1]

lemma cand_E_bounds {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) : 0 ≤ QE D n k θ ∧ QE D n k θ ≤ 1 :=
  ⟨QE_nonneg n k θ, QE_le_one H.hk H.hkn H.hconv hθ⟩

lemma cand_range : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Qc D n k η s q t θ ∧ Qc D n k η s q t θ ≤ 1 := by
  intro θ hθ
  unfold Qc
  split_ifs with h1 h2
  · exact cand_E_bounds H hθ
  · have hst : s < t := lt_of_le_of_lt (not_lt.1 h1) h2
    have hgt := cand_gt H hst
    have htI : t ∈ Icc D.lo D.hi := ⟨H.hs.trans hst.le, H.ht⟩
    have hE := cand_E_bounds H htI
    have hs0 := QE_nonneg (D := D) n k s
    constructor
    · unfold lineC; nlinarith [H.hq, H.hη, not_lt.1 h1]
    · have : lineC D n k η s q θ ≤ lineC D n k η s q t := by
        unfold lineC; nlinarith [H.hη, h2]
      linarith
  · exact cand_E_bounds H hθ

lemma cand_mono : MonotoneOn (Qc D n k η s q t) (Icc D.lo D.hi) := by
  have hEm := QE_monotoneOn H.hkn H.hconv
  intro x hx y hy hxy
  have hsI : ∀ {z}, z ∈ Icc D.lo D.hi → s ≤ z → s ∈ Icc D.lo D.hi :=
    fun hz hsz => ⟨H.hs, hsz.trans hz.2⟩
  unfold Qc
  by_cases hxs : x < s <;> by_cases hys : y < s <;> simp only [hxs, hys, if_true, if_false]
  · exact hEm hx hy hxy
  · push Not at hys
    have hEs := hEm hx (hsI hy hys) hxs.le
    by_cases hyt : y < t
    · simp only [hyt, if_true]
      unfold lineC; nlinarith [H.hq, H.hη]
    · simp only [hyt, if_false]; exact hEm hx hy hxy
  · exact absurd (lt_of_le_of_lt hxy hys) hxs
  · push Not at hxs hys
    by_cases hxt : x < t <;> by_cases hyt : y < t <;> simp only [hxt, hyt, if_true, if_false]
    · unfold lineC; nlinarith [H.hη]
    · push Not at hyt
      have hst : s < t := lt_of_le_of_lt hxs hxt
      have h1 := cand_g_after H hst ⟨hyt, hy.2⟩
      have : lineC D n k η s q x ≤ lineC D n k η s q y := by unfold lineC; nlinarith [H.hη]
      linarith
    · exact absurd (lt_of_le_of_lt hxy hyt) hxt
    · exact hEm hx hy hxy

lemma cand_diff (θ : ℝ) : QE D n k θ - Qc D n k η s q t θ =
    (Ico s t).indicator (fun θ => QE D n k θ - lineC D n k η s q θ) θ := by
  unfold Qc
  by_cases h1 : θ < s
  · simp [h1, indicator, show θ ∉ Ico s t from fun h => absurd h.1 (not_le.2 h1)]
  · by_cases h2 : θ < t
    · have : θ ∈ Ico s t := ⟨not_lt.1 h1, h2⟩
      simp [h1, h2, indicator, this]
    · simp [h1, h2, indicator, show θ ∉ Ico s t from fun h => h2 h.2]

lemma cand_MB_Ico : ∫ θ in Ico s t, (QE D n k θ - lineC D n k η s q θ) ∂D.law = 0 := by
  rw [setIntegral_congr_set (Ico_ae_eq_Icc (μ := D.law))]; exact H.hMB

lemma cand_CIF : CIF D n k (Qc D n k η s q t) := by
  have hgi : Integrable (fun θ => QE D n k θ - lineC D n k η s q θ) D.law :=
    integrable_of_contOn ((QE_continuous n k).sub lineC_cont).continuousOn
  have hQi : Integrable (Qc D n k η s q t) D.law :=
    Q_integrable (cand_mono H) (cand_range H)
  have hEi := integrable_of_contOn (D := D) (QE_continuous (D := D) n k).continuousOn
  unfold CIF
  intro θ hθ
  unfold cumAlloc
  rw [← sub_nonneg, ← integral_sub hEi.integrableOn hQi.integrableOn]
  simp_rw [cand_diff H]
  rw [setIntegral_indicator measurableSet_Ico]
  by_cases h1 : θ ≤ s
  · have : Icc θ D.hi ∩ Ico s t = Ico s t := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h3, h4⟩; exact ⟨⟨h1.trans h3, h4.le.trans H.ht⟩, h3, h4⟩
    rw [this, cand_MB_Ico H]
  push Not at h1
  by_cases h2 : t ≤ θ
  · have : Icc θ D.hi ∩ Ico s t = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Ico, mem_empty_iff_false, iff_false, not_and]
      intro h3 _ h5; linarith [h3.1]
    rw [this]; simp
  push Not at h2
  have hst : s < t := h1.trans h2
  have : Icc θ D.hi ∩ Ico s t = Ico θ t := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h3, _⟩, _, h5⟩; exact ⟨h3, h5⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4.le.trans H.ht⟩, h1.le.trans h3, h4⟩
  rw [this]
  have hsI : s ∈ Icc D.lo D.hi := ⟨H.hs, hst.le.trans H.ht⟩
  by_cases hg : QE D n k θ - lineC D n k η s q θ ≤ 0
  · -- g ≤ 0 on [s, θ]
    have hsplit := tail_sub hgi h1.le
    have hsplit2 := tail_sub hgi h2.le
    have hsplit3 := tail_sub hgi hst.le
    have hIco : ∫ x in Ico θ t, (QE D n k x - lineC D n k η s q x) ∂D.law =
        - ∫ x in Ico s θ, (QE D n k x - lineC D n k η s q x) ∂D.law := by
      have := cand_MB_Ico H
      linarith
    rw [hIco, neg_nonneg]
    apply setIntegral_nonpos measurableSet_Ico
    intro x hx
    have := g_conv (η := η) (s := s) (q := q) H.hconv hsI hθ hx.1 hx.2.le
    rw [cand_gs H] at this
    have h3 : 0 < θ - s := by linarith
    nlinarith [H.hq, hx.1, hx.2]
  · push Not at hg
    apply setIntegral_nonneg measurableSet_Ico
    intro x hx
    have hxI : x ∈ Icc D.lo D.hi := ⟨hθ.1.trans hx.1, hx.2.le.trans H.ht⟩
    have := g_conv (η := η) (s := s) (q := q) H.hconv hsI hxI h1.le hx.1
    rw [cand_gs H] at this
    have h3 : 0 < θ - s := by linarith
    nlinarith [H.hq, hx.1, hx.2]

lemma cand_IC : ICcond D η (Qc D n k η s q t) (Uc D n k η s q) := by
  have hEm := QE_monotoneOn H.hkn H.hconv
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    unfold Uc
    by_cases hxs : x < s <;> by_cases hys : y < s <;> simp only [hxs, hys, if_true, if_false]
    · exact ⟨by linarith [hEm hx hy hxy], H.hlip x y hx.1 hxy hys.le⟩
    · push Not at hys
      have hq0 : q = 0 := by
        rcases H.hq0 with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt hx.1 hxs) (by rw [h]; exact lt_irrefl _)
      have hsI : s ∈ Icc D.lo D.hi := ⟨H.hs, hys.trans hy.2⟩
      have h1 := hEm hx hsI hxs.le
      have h2 := H.hlip x s hx.1 hxs.le le_rfl
      unfold lineC; rw [hq0]
      constructor <;> nlinarith [H.hη]
    · exact absurd (lt_of_le_of_lt hxy hys) hxs
    · unfold lineC; constructor <;> nlinarith [H.hη]
  · intro θ hθ
    unfold Uc Qc
    by_cases h1 : θ < s
    · simp [h1]
    · by_cases h2 : θ < t
      · simp [h1, h2]
      · simp only [h1, h2, if_false]
        push Not at h1 h2
        rcases H.hst' with hst | hsh
        · linarith [cand_g_after H hst ⟨h2, hθ.2⟩]
        · have hθs : θ = s := le_antisymm (hθ.2.trans hsh.ge) h1
          have hq0 : q = 0 := by
            rcases H.hq0 with h | h
            · exact h
            · exact absurd (h.symm.trans hsh) D.lo_lt_hi.ne
          rw [hθs]; unfold lineC; rw [hq0]; simp
  · intro θ hθ hlt
    have hθs : s ≤ θ := by
      by_contra h; push Not at h
      unfold Uc Qc at hlt; simp [h] at hlt
    have hline : HasDerivWithinAt (lineC D n k η s q) η (Ici θ) θ := by
      have : HasDerivAt (lineC D n k η s q) η θ := by
        unfold lineC
        have := ((hasDerivAt_id θ).sub_const s).const_mul η
        simpa using this.const_add (QE D n k s + q)
      exact this.hasDerivWithinAt
    refine hline.congr (fun y hy => ?_) ?_
    · have : ¬ y < s := not_lt.2 (hθs.trans hy.out)
      simp [Uc, this]
    · have : ¬ θ < s := not_lt.2 hθs
      simp [Uc, this]

lemma cand_adm : Admissible D η n k (Qc D n k η s q t) (Uc D n k η s q) :=
  ⟨cand_range H, cand_mono H, cand_CIF H, cand_IC H⟩

lemma cand_obj {α m : ℝ} (hα : 0 < α) (hα1 : α < 1) (hC : ∫ θ, cw α s m θ ∂D.law = 0)
    (hmt : α * t ≤ m) (hmt' : t < D.hi → m = α * t) :
    obj D α (Qc D n k η s q t) (Uc D n k η s q) = Kc D α η s m n k := by
  have hsI : s ∈ Icc D.lo D.hi := ⟨H.hs, H.hst.trans H.ht⟩
  rw [obj_identity hα hα1 hsI hC (cand_adm H)]
  have hS1 : S1 D α s m n k (Qc D n k η s q t) = 0 := by
    unfold S1
    have : (fun θ => Mw α s m θ * (QE D n k θ - Qc D n k η s q t θ)) =
        (Ico s t).indicator (fun θ => m * (QE D n k θ - lineC D n k η s q θ)) := by
      funext θ
      rw [cand_diff H]
      by_cases h : θ ∈ Ico s t
      · have h1 : ¬ θ < s := not_lt.2 h.1
        have h2 : α * θ ≤ m := le_trans (mul_le_mul_of_nonneg_left h.2.le hα.le) hmt
        simp [indicator, h, Mw, h1, max_eq_left h2]
      · simp [indicator, h]
    rw [this, integral_indicator measurableSet_Ico, integral_const_mul, cand_MB_Ico H, mul_zero]
  have hS2 : S2 D α s m (Qc D n k η s q t) (Uc D n k η s q) = 0 := by
    unfold S2
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mem_Ico (D := D)] with θ hθ
    simp only [Pi.zero_apply]
    by_cases h1 : θ < s
    · simp [Qc, Uc, h1]
    · by_cases h2 : θ < t
      · simp [Qc, Uc, h1, h2]
      · push Not at h1 h2
        have htlt : t < D.hi := lt_of_le_of_lt h2 hθ.2
        have hm := hmt' htlt
        have : Mw α s m θ = α * θ := by
          simp only [Mw, not_lt.2 h1, if_false]
          exact max_eq_right (by rw [hm]; exact mul_le_mul_of_nonneg_left h2 hα.le)
        rw [this]; ring
  have hS3 : S3 D α η s m (Uc D n k η s q) = 0 := by
    unfold S3
    apply integral_eq_zero_of_ae
    filter_upwards with θ
    simp only [Pi.zero_apply]
    have hc := clampS_mem (θ := θ) (hsI.2)
    have h1 : ¬ clampS s D.hi θ < s := not_lt.2 hc.1
    have h2 : ¬ s < s := lt_irrefl s
    simp only [Gw, Uc, h1, h2, if_false, lineC]
    ring
  rw [hS1, hS2, hS3]; ring

end Cand

end SMInfra

-- ==== P1i

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-- implicit function continuity for a strictly antitone family -/
lemma implicit_cont {φ : ℝ → ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ x ∈ Icc a b, ∀ y, ContinuousAt (fun p : ℝ × ℝ => φ p.1 p.2) (x, y))
    (hanti : ∀ x ∈ Icc a b, StrictAnti (φ x)) {r : ℝ → ℝ}
    (hr : ∀ x ∈ Icc a b, φ x (r x) = 0) : ContinuousOn r (Icc a b) := by
  intro x0 hx0
  have hline : ∀ y : ℝ, Tendsto (fun x : ℝ => (x, y)) (𝓝[Icc a b] x0) (𝓝 (x0, y)) := fun y =>
    ((continuous_id.prodMk continuous_const).tendsto x0).mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a' ha'
    have hpos : 0 < φ x0 a' := by rw [← hr x0 hx0]; exact hanti x0 hx0 ha'
    have hev := (hline a').eventually ((hφ x0 hx0 a').eventually (lt_mem_nhds hpos))
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hxI
    by_contra hle; push Not at hle
    have := (hanti x hxI).antitone hle
    rw [hr x hxI] at this
    linarith
  · intro a' ha'
    have hneg : φ x0 a' < 0 := by rw [← hr x0 hx0]; exact hanti x0 hx0 ha'
    have hev := (hline a').eventually ((hφ x0 hx0 a').eventually (gt_mem_nhds hneg))
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hxI
    by_contra hle; push Not at hle
    have := (hanti x hxI).antitone hle
    rw [hr x hxI] at this
    linarith

lemma ae_ne (x0 : ℝ) : ∀ᵐ θ ∂D.law, θ ≠ x0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact measure_singleton x0

/-- the FOC function `Ψ(s,m) = ∫ c` -/
lemma Psi_continuousAt {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (p0 : ℝ × ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ θ, cw α p.1 p.2 θ ∂D.law) p0 := by
  apply continuousAt_of_dominated (bound := fun _ => 2 * (|p0.2| + 1 + α * D.hi + 1))
  · exact Eventually.of_forall fun p => (cw_measurable α p.1 p.2).aestronglyMeasurable
  · have : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, |p.2| < |p0.2| + 1 := by
      have hc : ContinuousAt (fun p : ℝ × ℝ => |p.2|) p0 := by fun_prop
      exact hc.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with p hp
    filter_upwards [ae_mem D] with θ hθ
    rw [Real.norm_eq_abs]
    have := cw_bdd (D := D) (s := p.1) (m := p.2) hα hα1 θ hθ
    linarith
  · exact integrable_const _
  · filter_upwards [ae_ne (D := D) p0.1] with θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, θ < p.1 :=
        (continuous_fst.continuousAt (x := p0)).eventually (lt_mem_nhds h)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hev] with p hp
      exact (cw_of_lt hp).symm
    · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, p.1 < θ :=
        (continuous_fst.continuousAt (x := p0)).eventually (gt_mem_nhds h)
      have hc : ContinuousAt (fun p : ℝ × ℝ => (1 - α) - max (p.2 - α * θ) 0) p0 := by fun_prop
      refine hc.congr ?_
      filter_upwards [hev] with p hp
      exact (cw_of_ge hp.le).symm

lemma QE_le_sum (n k : ℕ) (x : ℝ) : QE D n k x ≤ ∑ j ∈ Finset.range k, ((n - 1).choose j : ℝ) := by
  unfold QE
  apply Finset.sum_le_sum
  intro j _
  have h1 := cdf_nonneg D x
  have h2 := cdf_le_one D x
  have h3 : (1 - D.cdf x) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h4 : D.cdf x ^ (n - 1 - j) ≤ 1 := pow_le_one₀ h1 h2
  have h5 : 0 ≤ (1 - D.cdf x) ^ j := pow_nonneg (by linarith) _
  have h6 : 0 ≤ D.cdf x ^ (n - 1 - j) := pow_nonneg h1 _
  have h7 : (0 : ℝ) ≤ ((n - 1).choose j : ℝ) := Nat.cast_nonneg _
  calc ((n - 1).choose j : ℝ) * (1 - D.cdf x) ^ j * D.cdf x ^ (n - 1 - j)
      ≤ ((n - 1).choose j : ℝ) * 1 * 1 := by gcongr
    _ = _ := by ring

/-- mass-balance function `MB(s,t) = ∫_{[s,t]} (Q_E − ℓ_s)` -/
noncomputable def MBf (D : ValueDist) (n k : ℕ) (η : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ θ, (Icc p.1 p.2).indicator (fun θ => QE D n k θ - lineC D n k η p.1 0 θ) θ ∂D.law

lemma MBf_eq {n k : ℕ} {η s t : ℝ} :
    MBf D n k η (s, t) = ∫ θ in Icc s t, (QE D n k θ - lineC D n k η s 0 θ) ∂D.law := by
  unfold MBf; rw [integral_indicator measurableSet_Icc]

lemma MBf_continuousAt {n k : ℕ} {η : ℝ} (hη : 0 < η) (p0 : ℝ × ℝ) :
    ContinuousAt (MBf D n k η) p0 := by
  set B := ∑ j ∈ Finset.range k, ((n - 1).choose j : ℝ)
  apply continuousAt_of_dominated
    (bound := fun _ => 2 * B + η * (D.hi + |p0.1| + 1))
  · refine Eventually.of_forall fun p => ?_
    exact (((QE_continuous n k).sub lineC_cont).measurable.indicator
      measurableSet_Icc).aestronglyMeasurable
  · have : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, |p.1| < |p0.1| + 1 := by
      have hc : ContinuousAt (fun p : ℝ × ℝ => |p.1|) p0 := by fun_prop
      exact hc.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with p hp
    filter_upwards [ae_mem D] with θ hθ
    rw [Real.norm_eq_abs]
    have hE1 := QE_le_sum (D := D) n k θ
    have hE2 := QE_le_sum (D := D) n k p.1
    have hE3 := QE_nonneg (D := D) n k θ
    have hE4 := QE_nonneg (D := D) n k p.1
    have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
    have hab : |θ - p.1| ≤ D.hi + |p0.1| + 1 := by
      rw [abs_le]; constructor <;> linarith [hθ.2, le_abs_self p.1, neg_abs_le p.1]
    by_cases hin : θ ∈ Icc p.1 p.2
    · rw [indicator_of_mem hin]
      unfold lineC
      have : |η * (θ - p.1)| ≤ η * (D.hi + |p0.1| + 1) := by
        rw [abs_mul, abs_of_pos hη]; exact mul_le_mul_of_nonneg_left hab hη.le
      rw [abs_le] at this ⊢
      constructor <;> nlinarith
    · rw [indicator_of_notMem hin, abs_zero]
      have : 0 ≤ B := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
      have := mul_nonneg hη.le (show (0:ℝ) ≤ D.hi + |p0.1| + 1 by
        linarith [abs_nonneg p0.1, D.lo_nonneg, D.lo_lt_hi])
      linarith
  · exact integrable_const _
  · filter_upwards [ae_ne (D := D) p0.1, ae_ne (D := D) p0.2] with θ h1 h2
    have hcont : ContinuousAt (fun p : ℝ × ℝ => QE D n k θ - lineC D n k η p.1 0 θ) p0 := by
      unfold lineC
      have := (QE_continuous (D := D) n k)
      fun_prop
    by_cases hin : p0.1 < θ ∧ θ < p0.2
    · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, p.1 < θ ∧ θ < p.2 :=
        ((continuous_fst.continuousAt (x := p0)).eventually (gt_mem_nhds hin.1)).and
          ((continuous_snd.continuousAt (x := p0)).eventually (lt_mem_nhds hin.2))
      refine hcont.congr ?_
      filter_upwards [hev] with p hp
      rw [indicator_of_mem (show θ ∈ Icc p.1 p.2 from ⟨hp.1.le, hp.2.le⟩)]
    · have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 p0, θ < p.1 ∨ p.2 < θ := by
        rcases not_and_or.1 hin with h | h
        · push Not at h
          have h' : θ < p0.1 := lt_of_le_of_ne h h1
          filter_upwards [(continuous_fst.continuousAt (x := p0)).eventually (lt_mem_nhds h')]
            with p hp
          exact Or.inl hp
        · push Not at h
          have h' : p0.2 < θ := lt_of_le_of_ne h (Ne.symm h2)
          filter_upwards [(continuous_snd.continuousAt (x := p0)).eventually (gt_mem_nhds h')]
            with p hp
          exact Or.inr hp
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hev] with p hp
      rw [indicator_of_notMem]
      rintro ⟨ha, hb⟩
      rcases hp with hp | hp <;> linarith

end SMInfra

-- ==== P1j

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

section Exist
variable {n k : ℕ} {η α : ℝ}

lemma theta_dagger (hη : 0 < η) :
    ∃ θd ∈ Icc D.lo D.hi, (∀ y ∈ Icc D.lo D.hi, QE D n k θd - η * θd ≤ QE D n k y - η * y) ∧
      (∀ x ∈ Icc D.lo D.hi, x < θd → QE D n k θd - η * θd < QE D n k x - η * x) := by
  set g0 : ℝ → ℝ := fun θ => QE D n k θ - η * θ with hg0
  have hg0c : Continuous g0 := (QE_continuous n k).sub (continuous_const.mul continuous_id)
  set S := {θ | θ ∈ Icc D.lo D.hi ∧ ∀ y ∈ Icc D.lo D.hi, g0 θ ≤ g0 y} with hS
  have hne : S.Nonempty := by
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 D.lo_lt_hi.le)
      hg0c.continuousOn
    exact ⟨x, hx, fun y hy => hmin hy⟩
  have hclosed : IsClosed S := by
    have : S = Icc D.lo D.hi ∩ ⋂ y ∈ Icc D.lo D.hi, {θ | g0 θ ≤ g0 y} := by
      ext θ
      simp only [hS, mem_inter_iff, mem_iInter]
      rfl
    rw [this]
    exact isClosed_Icc.inter (isClosed_biInter fun y _ => isClosed_le hg0c continuous_const)
  have hbdd : BddBelow S := ⟨D.lo, fun θ hθ => hθ.1.1⟩
  have hmem := hclosed.csInf_mem hne hbdd
  refine ⟨sInf S, hmem.1, hmem.2, fun x hx hlt => ?_⟩
  by_contra hle; push Not at hle
  have hxS : x ∈ S := ⟨hx, fun y hy => hle.trans (hmem.2 y hy)⟩
  exact absurd (csInf_le hbdd hxS) (not_le.2 hlt)

lemma td_lip (hconv : ConvexOn ℝ (Icc D.lo D.hi) (QE D n k)) {θd : ℝ} (hθd : θd ∈ Icc D.lo D.hi)
    (hmin : ∀ y ∈ Icc D.lo D.hi, QE D n k θd - η * θd ≤ QE D n k y - η * y) :
    ∀ x y, D.lo ≤ x → x ≤ y → y ≤ θd → QE D n k y - QE D n k x ≤ η * (y - x) := by
  intro x y hx hxy hy
  rcases eq_or_lt_of_le (hxy.trans hy) with h | h
  · have : y = x := le_antisymm (hy.trans h.ge) hxy
    rw [this]; simp
  · have hxI : x ∈ Icc D.lo D.hi := ⟨hx, h.le.trans hθd.2⟩
    have h3 := convex_three hconv hxI hθd hxy hy
    have h4 := hmin x hxI
    have key : (θd - x) * (QE D n k y - QE D n k x - η * (y - x)) ≤ 0 := by nlinarith
    by_contra hc; push Not at hc
    have : 0 < (θd - x) * (QE D n k y - QE D n k x - η * (y - x)) :=
      mul_pos (by linarith) (by linarith)
    linarith

lemma td_deriv (hconv : ConvexOn ℝ (Icc D.lo D.hi) (QE D n k)) {θd : ℝ}
    (hθd : θd ∈ Icc D.lo D.hi)
    (hstrict : ∀ x ∈ Icc D.lo D.hi, x < θd → QE D n k θd - η * θd < QE D n k x - η * x) :
    ∀ θ ∈ Ioo D.lo θd, ∃ d < η, HasDerivWithinAt (QE D n k) d (Ici θ) θ := by
  intro θ hθ
  have hint : θ ∈ interior (Icc D.lo D.hi) := by
    rw [interior_Icc]; exact ⟨hθ.1, hθ.2.trans_le hθd.2⟩
  have h1 := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hint
  have hθI : θ ∈ Icc D.lo D.hi := ⟨hθ.1.le, hθ.2.le.trans hθd.2⟩
  have h2 := hconv.rightDeriv_le_slope hθI hθd hθ.2 h1.differentiableWithinAt
  have h3 := hstrict θ hθI hθ.2
  refine ⟨_, lt_of_le_of_lt h2 ?_, h1.Ici_of_Ioi⟩
  rw [slope_def_field, div_lt_iff₀ (by linarith [hθ.2])]
  linarith

/-- the FOC function, made strictly antitone in `m` -/
noncomputable def Phi (D : ValueDist) (α s m : ℝ) : ℝ :=
  ∫ θ, cw α s m θ ∂D.law - min (m - α * s) 0

lemma law_Ici_pos {s : ℝ} (hs : D.lo ≤ s) (hsh : s < D.hi) : 0 < D.law.real (Ici s) := by
  rw [Measure.real]
  exact ENNReal.toReal_pos (lt_of_lt_of_le (law_Icc_pos (D := D) hs hsh le_rfl)
    (measure_mono Icc_subset_Ici_self)).ne' (measure_ne_top _ _)

lemma Psi_low (hα1 : α < 1) {s m : ℝ} (hm : m ≤ α * s) (hα : 0 < α) :
    ∫ θ, cw α s m θ ∂D.law = (1 - α) * D.law.real (Ici s) := by
  have : (fun θ => cw α s m θ) = (Ici s).indicator (fun _ => 1 - α) := by
    funext θ
    by_cases h : θ < s
    · rw [cw_of_lt h, indicator_of_notMem (fun h' : θ ∈ Ici s => absurd h'.out (not_le.2 h))]
    · push Not at h
      rw [cw_of_ge h, indicator_of_mem (show θ ∈ Ici s from h)]
      have : m - α * θ ≤ 0 := by nlinarith
      rw [max_eq_right this]; ring
  rw [this, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
  ring

lemma Phi_anti (hα : 0 < α) (hα1 : α < 1) {s : ℝ} (hs : D.lo ≤ s) (hsh : s < D.hi) :
    StrictAnti (fun m => Phi D α s m) := by
  intro m1 m2 h12
  have hci : ∀ m, Integrable (cw α s m) D.law := fun m =>
    integrable_of_bdd (cw_measurable α s m).aestronglyMeasurable _ (cw_bdd hα hα1)
  have hle : ∀ θ, cw α s m2 θ ≤ cw α s m1 θ := by
    intro θ
    by_cases h : θ < s
    · rw [cw_of_lt h, cw_of_lt h]
    · push Not at h
      rw [cw_of_ge h, cw_of_ge h]
      linarith [max_le_max (show m1 - α * θ ≤ m2 - α * θ by linarith) (le_refl (0:ℝ))]
  have hI : ∫ θ, cw α s m2 θ ∂D.law ≤ ∫ θ, cw α s m1 θ ∂D.law :=
    integral_mono (hci m2) (hci m1) hle
  unfold Phi
  by_cases hm1 : m1 < α * s
  · have : min (m1 - α * s) 0 < min (m2 - α * s) 0 := by
      rw [min_eq_left (by linarith : m1 - α * s ≤ 0)]
      exact lt_min (by linarith) (by linarith)
    linarith
  · push Not at hm1
    have hmin1 : min (m1 - α * s) 0 = 0 := min_eq_right (by linarith)
    have hmin2 : min (m2 - α * s) 0 = 0 := min_eq_right (by linarith)
    show ∫ θ, cw α s m2 θ ∂D.law - min (m2 - α * s) 0 < ∫ θ, cw α s m1 θ ∂D.law - min (m1 - α * s) 0
    rw [hmin1, hmin2]
    -- strict decrease of the integral
    set h : ℝ → ℝ := fun θ => max (m2 - α * θ) 0 - max (m1 - α * θ) 0
    have hhc : Continuous h := by simp only [h]; fun_prop
    have hdiff : ∀ θ, s ≤ θ → cw α s m1 θ - cw α s m2 θ = h θ := by
      intro θ hθ; rw [cw_of_ge hθ, cw_of_ge hθ]; simp only [h]; ring
    have hpos : 0 < ∫ θ in Icc s D.hi, h θ ∂D.law := by
      apply setIntegral_Icc_pos_of_cont hs hsh le_rfl hhc
      · intro θ _
        simp only [h]
        linarith [max_le_max (show m1 - α * θ ≤ m2 - α * θ by linarith) (le_refl (0:ℝ))]
      · exact ⟨le_rfl, hsh.le⟩
      · simp only [h]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        linarith
    have h2 : ∫ θ in Icc s D.hi, h θ ∂D.law ≤
        ∫ θ, (cw α s m1 θ - cw α s m2 θ) ∂D.law := by
      rw [setIntegral_congr_fun measurableSet_Icc (fun θ hθ => (hdiff θ hθ.1).symm)]
      exact setIntegral_le_integral ((hci m1).sub (hci m2))
        (Eventually.of_forall fun θ => by simp only [Pi.zero_apply]; linarith [hle θ])
    rw [integral_sub (hci m1) (hci m2)] at h2
    linarith

lemma Phi_continuousAt (hα : 0 < α) (hα1 : α < 1) (p0 : ℝ × ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => Phi D α p.1 p.2) p0 := by
  unfold Phi
  exact (Psi_continuousAt hα hα1 p0).sub (by fun_prop)

lemma Phi_root (hα : 0 < α) (hα1 : α < 1) {s : ℝ} (hs : D.lo ≤ s) (hsh : s < D.hi) :
    ∃ m, Phi D α s m = 0 := by
  have hcont : ContinuousOn (fun m => Phi D α s m) (Icc (α * s) (α * D.hi + 1)) := by
    intro m _
    exact ((Phi_continuousAt hα hα1 (s, m)).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hab : α * s ≤ α * D.hi + 1 := by nlinarith
  have hL : 0 < Phi D α s (α * s) := by
    unfold Phi
    rw [Psi_low hα1 le_rfl hα, sub_self, min_self, sub_zero]
    exact mul_pos (by linarith) (law_Ici_pos hs hsh)
  have hR : Phi D α s (α * D.hi + 1) < 0 := by
    unfold Phi
    rw [min_eq_right (by nlinarith), sub_zero]
    have hci := integrable_of_bdd (D := D) (cw_measurable α s (α * D.hi + 1)).aestronglyMeasurable
      _ (cw_bdd hα hα1)
    have hle : ∫ θ, cw α s (α * D.hi + 1) θ ∂D.law ≤ ∫ θ, (Ici s).indicator (fun _ => -α) θ ∂D.law := by
      apply integral_mono_ae hci ((integrable_const _).indicator measurableSet_Ici)
      filter_upwards [ae_mem D] with θ hθ
      by_cases h : θ < s
      · rw [cw_of_lt h, indicator_of_notMem (fun h' : θ ∈ Ici s => absurd h'.out (not_le.2 h))]
      · push Not at h
        rw [cw_of_ge h, indicator_of_mem (show θ ∈ Ici s from h)]
        have : α * θ ≤ α * D.hi := mul_le_mul_of_nonneg_left hθ.2 hα.le
        rw [max_eq_left (by linarith)]; linarith
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul] at hle
    have := law_Ici_pos (D := D) hs hsh
    nlinarith
  obtain ⟨m, _, hm⟩ := intermediate_value_Icc' hab hcont ⟨hR.le, hL.le⟩
  exact ⟨m, hm⟩

lemma Phi_root_props (hα : 0 < α) (hα1 : α < 1) {s m : ℝ} (hs : D.lo ≤ s) (hsh : s < D.hi)
    (hm : Phi D α s m = 0) :
    ∫ θ, cw α s m θ ∂D.law = 0 ∧ α * s + (1 - α) ≤ m := by
  have hpos := law_Ici_pos (D := D) hs hsh
  have hms : α * s ≤ m := by
    by_contra h; push Not at h
    unfold Phi at hm
    rw [Psi_low hα1 h.le hα, min_eq_left (by linarith)] at hm
    have : 0 < (1 - α) * D.law.real (Ici s) := mul_pos (by linarith) hpos
    linarith
  have hC : ∫ θ, cw α s m θ ∂D.law = 0 := by
    unfold Phi at hm; rw [min_eq_right (by linarith)] at hm; linarith
  refine ⟨hC, ?_⟩
  by_contra h; push Not at h
  have hci := integrable_of_bdd (D := D) (cw_measurable α s m).aestronglyMeasurable
    _ (cw_bdd hα hα1)
  have hge : ∫ θ, (Ici s).indicator (fun _ => (1 - α) - (m - α * s)) θ ∂D.law ≤
      ∫ θ, cw α s m θ ∂D.law := by
    apply integral_mono_ae ((integrable_const _).indicator measurableSet_Ici) hci
    filter_upwards with θ
    by_cases h' : θ < s
    · rw [cw_of_lt h', indicator_of_notMem (fun h'' : θ ∈ Ici s => absurd h''.out (not_le.2 h'))]
    · push Not at h'
      rw [cw_of_ge h', indicator_of_mem (show θ ∈ Ici s from h')]
      have : α * s ≤ α * θ := mul_le_mul_of_nonneg_left h' hα.le
      have : max (m - α * θ) 0 ≤ m - α * s := max_le (by linarith) (by linarith)
      linarith
  rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, hC] at hge
  have : 0 < D.law.real (Ici s) * ((1 - α) - (m - α * s)) := mul_pos hpos (by linarith)
  linarith

end Exist

end SMInfra

-- ==== P1k

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

def GoodParams (D : ValueDist) (n k : ℕ) (η α s q t m : ℝ) : Prop :=
  CandHyp D n k η s q t ∧ α * s + (1 - α) ≤ m ∧ 0 < m ∧ ∫ θ, cw α s m θ ∂D.law = 0 ∧
    α * t ≤ m ∧ (t < D.hi → m = α * t) ∧
    (∀ θ ∈ Ioo D.lo s, ∃ d < η, HasDerivWithinAt (QE D n k) d (Ici θ) θ)

lemma params_exist {n k : ℕ} {η α : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hconv : ConvexOn ℝ (Icc D.lo D.hi) (QE D n k)) (hα : 0 < α) (hα1 : α < 1) :
    ∃ s q t m : ℝ, GoodParams D n k η α s q t m := by
  obtain ⟨θd, hθd, hmin, hstrict⟩ := theta_dagger (D := D) (n := n) (k := k) hη
  have hlip := td_lip hconv hθd hmin
  have hder := td_deriv hconv hθd hstrict
  have hhi0 : 0 ≤ D.hi := D.lo_nonneg.trans D.lo_lt_hi.le
  rcases eq_or_lt_of_le hθd.2 with hdh | hdh
  · refine ⟨D.hi, 0, D.hi, α * D.hi + (1 - α), ⟨hk, hkn, hη, hconv, D.lo_lt_hi.le, le_rfl,
      le_rfl, le_rfl, Or.inl rfl, Or.inr rfl,
      fun x y hx hxy hy => hlip x y hx hxy (hy.trans hdh.ge), ?_⟩, le_rfl, ?_, ?_, ?_,
      fun h => absurd h (lt_irrefl _), fun θ hθ => hder θ ⟨hθ.1, hθ.2.trans_le hdh.ge⟩⟩
    · rw [Icc_self]; exact setIntegral_measure_zero _ (measure_singleton _)
    · nlinarith
    · apply integral_eq_zero_of_ae
      filter_upwards [ae_mem_Ico (D := D)] with θ hθ
      exact cw_of_lt hθ.2
    · linarith
  · have hroot : ∀ s ∈ Icc D.lo θd, ∃ m, Phi D α s m = 0 :=
      fun s hs => Phi_root hα hα1 hs.1 (hs.2.trans_lt hdh)
    set mfun : ℝ → ℝ := fun s =>
      if h : s ∈ Icc D.lo θd then Classical.choose (hroot s h) else 0 with hmfun
    have hmf : ∀ s ∈ Icc D.lo θd, Phi D α s (mfun s) = 0 := fun s hs => by
      simp only [mfun, dif_pos hs]; exact Classical.choose_spec (hroot s hs)
    have hmcont : ContinuousOn mfun (Icc D.lo θd) :=
      implicit_cont (φ := fun s m => Phi D α s m) (fun x _ y => Phi_continuousAt hα hα1 (x, y))
        (fun x hx => Phi_anti hα hα1 hx.1 (hx.2.trans_lt hdh)) hmf
    set tfun : ℝ → ℝ := fun s => min D.hi (mfun s / α) with htfun
    have htcont : ContinuousOn tfun (Icc D.lo θd) :=
      (continuous_min.comp_continuousOn (continuousOn_const.prodMk (hmcont.div_const α)) :)
    set ψ : ℝ → ℝ := fun s => MBf D n k η (s, tfun s) with hψ
    have hψcont : ContinuousOn ψ (Icc D.lo θd) := by
      have hMB : Continuous (MBf D n k η) :=
        continuous_iff_continuousAt.2 (MBf_continuousAt hη)
      exact hMB.comp_continuousOn (continuousOn_id.prodMk htcont)
    have hprops : ∀ s ∈ Icc D.lo θd,
        ∫ θ, cw α s (mfun s) θ ∂D.law = 0 ∧ α * s + (1 - α) ≤ mfun s :=
      fun s hs => Phi_root_props hα hα1 hs.1 (hs.2.trans_lt hdh) (hmf s hs)
    have hst : ∀ s ∈ Icc D.lo θd, s < tfun s := by
      intro s hs
      have := (hprops s hs).2
      apply lt_min (hs.2.trans_lt hdh)
      rw [lt_div_iff₀ hα]; linarith
    have hψθd : 0 ≤ ψ θd := by
      simp only [ψ]; rw [MBf_eq]
      apply setIntegral_nonneg measurableSet_Icc
      intro θ hθ
      have hθI : θ ∈ Icc D.lo D.hi := ⟨hθd.1.trans hθ.1, hθ.2.trans (min_le_left _ _)⟩
      have := hmin θ hθI
      unfold lineC; linarith
    have pack : ∀ s ∈ Icc D.lo θd, ∀ q, 0 ≤ q → (q = 0 ∨ s = D.lo) →
        ∫ θ in Icc s (tfun s), (QE D n k θ - lineC D n k η s q θ) ∂D.law = 0 →
        ∃ s q t m : ℝ, GoodParams D n k η α s q t m := by
      intro s hs q hq hq0 hMB
      obtain ⟨hC, hJ⟩ := hprops s hs
      refine ⟨s, q, tfun s, mfun s, ⟨hk, hkn, hη, hconv, hs.1, (hst s hs).le, min_le_left _ _,
        hq, hq0, Or.inl (hst s hs), fun x y hx hxy hy => hlip x y hx hxy (hy.trans hs.2), hMB⟩,
        hJ, ?_, hC, ?_, ?_, fun θ hθ => hder θ ⟨hθ.1, hθ.2.trans_le hs.2⟩⟩
      · nlinarith [D.lo_nonneg, hs.1]
      · have : tfun s ≤ mfun s / α := min_le_right _ _
        rw [le_div_iff₀ hα] at this; linarith
      · intro ht
        have : tfun s = mfun s / α := by
          rcases min_choice D.hi (mfun s / α) with h | h
          · simp only [tfun] at ht; rw [h] at ht; exact absurd ht (lt_irrefl _)
          · exact h
        rw [this]; field_simp
    by_cases hlo : ψ D.lo < 0
    · obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc hθd.1 hψcont ⟨hlo.le, hψθd⟩
      refine pack s hs 0 le_rfl (Or.inl rfl) ?_
      rw [← MBf_eq]; exact hψs
    · push Not at hlo
      have hloI : D.lo ∈ Icc D.lo θd := ⟨le_rfl, hθd.1⟩
      set L := D.law.real (Icc D.lo (tfun D.lo)) with hLdef
      have hL : 0 < L := by
        simp only [L, Measure.real]
        exact ENNReal.toReal_pos (law_Icc_pos (D := D) le_rfl (hst _ hloI)
          (min_le_left _ _)).ne' (measure_ne_top _ _)
      refine pack D.lo hloI (ψ D.lo / L) (div_nonneg hlo hL.le) (Or.inr rfl) ?_
      have hsub : ∀ θ, QE D n k θ - lineC D n k η D.lo (ψ D.lo / L) θ =
          (QE D n k θ - lineC D n k η D.lo 0 θ) - ψ D.lo / L := by
        intro θ; unfold lineC; ring
      simp_rw [hsub]
      have hgi : IntegrableOn (fun θ => QE D n k θ - lineC D n k η D.lo 0 θ)
          (Icc D.lo (tfun D.lo)) D.law :=
        (integrable_of_contOn ((QE_continuous n k).sub lineC_cont).continuousOn).integrableOn
      rw [integral_sub hgi (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
        ← MBf_eq, ← hLdef]
      have : MBf D n k η (D.lo, tfun D.lo) = ψ D.lo := rfl
      rw [this]
      field_simp
      ring

end SMInfra

-- ==== P1l

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

theorem prop1 (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n)
    (hη : 0 < η) (hconv : ConvexOn ℝ (Set.Icc D.lo D.hi) (QE D n k))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    ∃ θ1 θ2 : ℝ, PropOneForm D η n k Q U θ1 θ2 := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨s, q, t, m, H, hJ, hm, hC, hmt, hmt', hder⟩ :=
    params_exist (D := D) hk hkn hη hconv hα0 hα1
  have hsI : s ∈ Icc D.lo D.hi := ⟨H.hs, H.hst.trans H.ht⟩
  have hobjc := cand_obj H hα0 hα1 hC hmt hmt'
  have hle : Kc D α η s m n k ≤ obj D α Q U := hobjc ▸ hopt.2 _ _ (cand_adm H)
  obtain ⟨F1, F2, F3, F4⟩ := cert_eq hα0 hα1 hsI hJ hm hC hopt.1 hle
  obtain ⟨hQr, hmono, hcif, hIC⟩ := hopt.1
  have hUc := IC_continuousOn hIC
  have hQi := Q_integrable hmono hQr
  have hEc : Continuous (QE D n k) := QE_continuous n k
  have hEi := integrable_of_contOn (D := D) hEc.continuousOn
  have hlot : D.lo ≤ t := H.hs.trans H.hst
  -- Dfun vanishes on [t, θ̄]
  have F2' : ∀ x ∈ Icc t D.hi, Dfun D n k Q x = 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h]; exact tail_hi _
    · have htlt : t < D.hi := lt_of_le_of_lt hx.1 h
      exact F2 x ⟨hlot.trans hx.1, hx.2⟩ (H.hst.trans hx.1)
        (by rw [hmt' htlt]; exact mul_le_mul_of_nonneg_left hx.1 hα0.le)
  have D1 : ∀ θ ∈ Ioo D.lo s, Q θ = QE D n k θ :=
    dfun_zero_to_eq hmono hQr le_rfl hsI.2 F1
  have D2 : ∀ θ ∈ Ioo t D.hi, Q θ = QE D n k θ :=
    dfun_zero_to_eq hmono hQr hlot le_rfl F2'
  have D3 : ∀ θ ∈ Ioo D.lo t, Q θ = U θ := by
    apply ae_eq_to_eq hmono hUc le_rfl H.ht
    filter_upwards [F3] with θ hθ hθI
    apply hθ ⟨hθI.1.le, hθI.2.le.trans H.ht⟩
    by_cases h : θ < s
    · exact Or.inl h
    · right
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hθI.2 hα0) hmt
  -- U = Q_E on (θ̲, s)
  have D4 : ∀ θ ∈ Ioo D.lo s, U θ = QE D n k θ := fun θ hθ =>
    (D3 θ ⟨hθ.1, hθ.2.trans_le H.hst⟩).symm.trans (D1 θ hθ)
  have hNT : NoTension D η n k Q U D.lo s := by
    intro θ hθ
    refine ⟨D3 θ ⟨hθ.1, hθ.2.trans_le H.hst⟩, D4 θ hθ, ?_⟩
    obtain ⟨d, hd, hderiv⟩ := hder θ hθ
    refine ⟨d, hd, hderiv.congr_of_eventuallyEq ?_ (D4 θ hθ)⟩
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hθ.1 hθ.2)] with y hy
    exact D4 y hy
  rcases H.hst' with hst | hsh
  swap
  · -- s = θ̄
    have hth : t = D.hi := le_antisymm H.ht (hsh ▸ H.hst)
    refine ⟨D.hi, D.hi, D.lo_lt_hi.le, le_rfl, le_rfl, hsh ▸ hNT, ⟨fun θ hθ => ?_, ?_⟩,
      fun θ hθ => ?_⟩
    · exact absurd (hθ.1.trans hθ.2) (lt_irrefl _)
    · simp
    · exact absurd (hθ.1.trans hθ.2) (lt_irrefl _)
  -- main case s < t
  set ℓ := lineC D n k η s q with hℓ
  have hℓd : ∀ θ, HasDerivWithinAt ℓ η (Ici θ) θ := by
    intro θ
    have : HasDerivAt (fun x => QE D n k s + q + η * (x - s)) η θ := by
      have := ((hasDerivAt_id θ).sub_const s).const_mul η
      simpa using this.const_add (QE D n k s + q)
    exact this.hasDerivWithinAt
  -- U(s) = Q_E(s) + q
  have hDs : Dfun D n k Q s = 0 := F1 s ⟨H.hs, le_rfl⟩
  have hDt : Dfun D n k Q t = 0 := F2' t ⟨le_rfl, H.ht⟩
  have hgi : Integrable (fun θ => QE D n k θ - Q θ) D.law := hEi.sub hQi
  have hIco : ∫ θ in Ico s t, (QE D n k θ - Q θ) ∂D.law = 0 := by
    rw [← tail_sub hgi hst.le]; unfold Dfun at hDs hDt; rw [hDs, hDt, sub_zero]
  have hUs : U s = QE D n k s + q := by
    have e1 : ∫ θ in Ioo s t, (QE D n k θ - (U s + η * (θ - s))) ∂D.law = 0 := by
      have : ∫ θ in Ioo s t, (QE D n k θ - (U s + η * (θ - s))) ∂D.law =
          ∫ θ in Ioo s t, (QE D n k θ - Q θ) ∂D.law := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro θ hθ
        have h1 := D3 θ ⟨H.hs.trans_lt hθ.1, hθ.2⟩
        have h2 := F4 θ ⟨hθ.1.le, hθ.2.le.trans H.ht⟩
        simp only; rw [h1, h2]
      rw [this, setIntegral_congr_set (Ioo_ae_eq_Ico (μ := D.law))]; exact hIco
    have e2 : ∫ θ in Ioo s t, (QE D n k θ - ℓ θ) ∂D.law = 0 := by
      rw [setIntegral_congr_set (Ioo_ae_eq_Ico (μ := D.law))]; exact cand_MB_Ico H
    have hi1 : IntegrableOn (fun θ => QE D n k θ - (U s + η * (θ - s))) (Ioo s t) D.law :=
      (integrable_of_contOn (D := D) (by fun_prop)).integrableOn
    have hi2 : IntegrableOn (fun θ => QE D n k θ - ℓ θ) (Ioo s t) D.law :=
      (integrable_of_contOn (D := D) (hEc.sub lineC_cont).continuousOn).integrableOn
    have e3 := integral_sub hi2 hi1
    rw [e1, e2, sub_zero] at e3
    have e4 : ∫ θ in Ioo s t, ((QE D n k θ - ℓ θ) - (QE D n k θ - (U s + η * (θ - s)))) ∂D.law =
        ∫ θ in Ioo s t, (U s - QE D n k s - q) ∂D.law := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ _; simp only [hℓ, lineC]; ring
    rw [e4, setIntegral_const, smul_eq_mul] at e3
    have hpos : 0 < D.law.real (Ioo s t) := by
      rw [Measure.real, measure_congr (Ioo_ae_eq_Icc (μ := D.law))]
      exact ENNReal.toReal_pos (law_Icc_pos (D := D) H.hs hst H.ht).ne' (measure_ne_top _ _)
    rcases mul_eq_zero.1 e3 with h | h
    · linarith
    · linarith
  have hUℓ : ∀ θ ∈ Icc s D.hi, U θ = ℓ θ := by
    intro θ hθ; rw [F4 θ hθ, hUs]; rfl
  have hUd : ∀ θ ∈ Ioo s D.hi, HasDerivWithinAt U η (Ici θ) θ := by
    intro θ hθ
    refine (hℓd θ).congr_of_eventuallyEq ?_ (hUℓ θ ⟨hθ.1.le, hθ.2.le⟩)
    filter_upwards [Ico_mem_nhdsGE hθ.2] with y hy
    exact hUℓ y ⟨hθ.1.le.trans hy.1, hy.2.le⟩
  -- the end of the no-effort region
  set S := {θ | θ ∈ Icc t D.hi ∧ (θ = t ∨ QE D n k θ ≤ ℓ θ)} with hS
  have hSne : S.Nonempty := ⟨t, ⟨le_rfl, H.ht⟩, Or.inl rfl⟩
  have hSbdd : BddAbove S := ⟨D.hi, fun θ hθ => hθ.1.2⟩
  set z := sSup S with hz
  have htz : t ≤ z := le_csSup hSbdd ⟨⟨le_rfl, H.ht⟩, Or.inl rfl⟩
  have hzh : z ≤ D.hi := csSup_le hSne fun θ hθ => hθ.1.2
  have Z1 : ∀ θ ∈ Ioo z D.hi, ℓ θ < QE D n k θ := by
    intro θ hθ
    by_contra h; push Not at h
    have : θ ∈ S := ⟨⟨htz.trans hθ.1.le, hθ.2.le⟩, Or.inr h⟩
    exact absurd (le_csSup hSbdd this) (not_le.2 hθ.1)
  have Z2 : ∀ θ ∈ Ioo t z, QE D n k θ = ℓ θ := by
    intro θ hθ
    obtain ⟨θ', hθ'S, hθθ'⟩ := exists_lt_of_lt_csSup hSne hθ.2
    have hg' : QE D n k θ' ≤ ℓ θ' := by
      rcases hθ'S.2 with h | h
      · exact absurd (h ▸ hθθ') (not_lt.2 hθ.1.le)
      · exact h
    have hθ'I : θ' ∈ Icc D.lo D.hi := ⟨hlot.trans hθ'S.1.1, hθ'S.1.2⟩
    have := g_conv (η := η) (s := s) (q := q) H.hconv hsI hθ'I (hst.le.trans hθ.1.le) hθθ'.le
    rw [cand_gs H] at this
    have hge := cand_g_after H hst ⟨hθ.1.le, hθ.2.le.trans hzh⟩
    have h1 : 0 < θ' - s := by linarith [hθ.1]
    have : QE D n k θ - ℓ θ ≤ 0 := by nlinarith [H.hq, hθθ', hθ.1]
    linarith
  have hDz : Dfun D n k Q z = 0 := F2' z ⟨htz, hzh⟩
  refine ⟨s, z, H.hs, hst.le.trans htz, hzh, hNT, ⟨?_, ?_⟩, ?_⟩
  · -- no-effort pointwise conditions
    have hQU : ∀ θ ∈ Ioo s z, Q θ = U θ := by
      apply ae_eq_to_eq hmono hUc H.hs hzh
      filter_upwards [ae_ne (D := D) t] with θ hθt hθ
      rcases lt_or_gt_of_ne hθt with h | h
      · exact D3 θ ⟨H.hs.trans_lt hθ.1, h⟩
      · rw [D2 θ ⟨h, hθ.2.trans_le hzh⟩, Z2 θ ⟨h, hθ.2⟩,
          hUℓ θ ⟨hθ.1.le, hθ.2.le.trans hzh⟩]
    intro θ hθ
    exact ⟨hQU θ hθ, hUd θ ⟨hθ.1, hθ.2.trans_le hzh⟩⟩
  · -- mass balance
    have h1 : ∫ θ in Ico s z, (QE D n k θ - Q θ) ∂D.law = 0 := by
      rw [← tail_sub hgi (hst.le.trans htz)]; unfold Dfun at hDs hDz; rw [hDs, hDz, sub_zero]
    rw [← setIntegral_congr_set (Ioo_ae_eq_Ico (μ := D.law)),
      integral_sub hEi.integrableOn hQi.integrableOn] at h1
    linarith
  · intro θ hθ
    have hθt : θ ∈ Ioo t D.hi := ⟨htz.trans_lt hθ.1, hθ.2⟩
    refine ⟨D2 θ hθt, ?_, hUd θ ⟨hst.trans hθt.1, hθ.2⟩⟩
    rw [hUℓ θ ⟨(hst.trans hθt.1).le, hθ.2.le⟩]
    exact Z1 θ hθ

end SMInfra

-- ==== Q4a

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-! ## Certificate with a third cutoff `r` (for Theorem 4) -/

noncomputable def Mw3 (α s m r θ : ℝ) : ℝ :=
  if θ < s then α * θ + (1 - α) else if θ < r then max m (α * θ) else α * θ + (1 - α)

noncomputable def cw3 (α s m r θ : ℝ) : ℝ := α * θ - Mw3 α s m r θ + (1 - α)

lemma cw3_of_lt {α s m r θ : ℝ} (h : θ < s) : cw3 α s m r θ = 0 := by
  simp only [cw3, Mw3, h, if_true]; ring

lemma cw3_of_ge_r {α s m r θ : ℝ} (h : r ≤ θ) (hs : s ≤ θ) : cw3 α s m r θ = 0 := by
  simp only [cw3, Mw3, not_lt.2 hs, not_lt.2 h, if_false]; ring

lemma cw3_mid {α s m r θ : ℝ} (h1 : s ≤ θ) (h2 : θ < r) :
    cw3 α s m r θ = (1 - α) - max (m - α * θ) 0 := by
  simp only [cw3, Mw3, not_lt.2 h1, h2, if_false, if_true]
  rcases le_total m (α * θ) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

lemma Mw3_sub_nonneg {α s m r θ : ℝ} (hα1 : α < 1) : 0 ≤ Mw3 α s m r θ - α * θ := by
  unfold Mw3; split_ifs
  · linarith
  · linarith [le_max_right m (α * θ)]
  · linarith

lemma Mw3_measurable (α s m r : ℝ) : Measurable (Mw3 α s m r) := by
  unfold Mw3
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) (by fun_prop))

lemma cw3_measurable (α s m r : ℝ) : Measurable (cw3 α s m r) := by
  unfold cw3; have := Mw3_measurable α s m r; fun_prop

lemma Mw3_mono {α s m r : ℝ} (hα : 0 ≤ α) (hJ : α * s + (1 - α) ≤ m) (hsr : s ≤ r)
    (hJr : m ≤ α * r + (1 - α)) (hα1 : α ≤ 1) : Monotone (Mw3 α s m r) := by
  intro x y hxy
  unfold Mw3
  by_cases hx : x < s <;> by_cases hy : y < s <;> by_cases hxr : x < r <;> by_cases hyr : y < r <;>
    simp only [hx, hy, hxr, hyr, if_true, if_false]
  all_goals first
    | nlinarith
    | exact absurd (lt_of_le_of_lt hxy hy) hx
    | exact absurd (lt_of_le_of_lt hxy hyr) hxr
    | exact le_trans (by nlinarith) (le_max_left m _)
    | exact max_le_max le_rfl (by nlinarith)
    | exact max_le (by nlinarith) (by nlinarith)
    | skip
  all_goals push Not at *
  all_goals first
    | exact absurd (lt_of_lt_of_le hxr hsr) (not_lt.2 hx)
    | nlinarith [le_max_left m (α * y), le_max_right m (α * y)]
    | skip

lemma Mw3_rightCont {α s m r : ℝ} (x : ℝ) : ContinuousWithinAt (Mw3 α s m r) (Ici x) x := by
  by_cases hx : x < s
  · have h1 : ContinuousWithinAt (fun θ => α * θ + (1 - α)) (Ici x) x := by fun_prop
    refine h1.congr_of_eventuallyEq ?_ (by simp [Mw3, hx])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with θ hθ
    simp [Mw3, hθ.out]
  · by_cases hxr : x < r
    · have h1 : ContinuousWithinAt (fun θ => max m (α * θ)) (Ici x) x := by fun_prop
      refine h1.congr_of_eventuallyEq ?_ (by simp [Mw3, hx, hxr])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxr), self_mem_nhdsWithin] with θ hθ hθx
      have : ¬ θ < s := fun h => hx (lt_of_le_of_lt hθx.out h)
      simp [Mw3, this, hθ.out]
    · have h1 : ContinuousWithinAt (fun θ => α * θ + (1 - α)) (Ici x) x := by fun_prop
      refine h1.congr (fun θ hθ => ?_) (by simp [Mw3, hx, hxr])
      have h2 : ¬ θ < s := fun h => hx (lt_of_le_of_lt hθ.out h)
      have h3 : ¬ θ < r := fun h => hxr (lt_of_le_of_lt hθ.out h)
      simp [Mw3, h2, h3]

noncomputable def MwS3 {α s m r : ℝ} (hα : 0 ≤ α) (hJ : α * s + (1 - α) ≤ m) (hsr : s ≤ r)
    (hJr : m ≤ α * r + (1 - α)) (hα1 : α ≤ 1) : StieltjesFunction ℝ where
  toFun := Mw3 α s m r
  mono' := Mw3_mono hα hJ hsr hJr hα1
  right_continuous' := Mw3_rightCont

lemma Mw3_bdd {α s m r : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∀ θ ∈ Icc D.lo D.hi, |Mw3 α s m r θ| ≤ |m| + α * D.hi + 1 := by
  intro θ hθ
  have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
  have h1 : α * θ ≤ α * D.hi := mul_le_mul_of_nonneg_left hθ.2 hα.le
  have h2 : 0 ≤ α * θ := mul_nonneg hα.le h0
  have hm := le_abs_self m
  have hm' := neg_abs_le m
  unfold Mw3; split_ifs
  · rw [abs_le]; constructor <;> linarith [abs_nonneg m]
  · rw [abs_le]; constructor
    · linarith [le_max_right m (α * θ)]
    · exact max_le (by linarith) (by linarith [abs_nonneg m])
  · rw [abs_le]; constructor <;> linarith [abs_nonneg m]

lemma cw3_bdd {α s m r : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∀ θ ∈ Icc D.lo D.hi, |cw3 α s m r θ| ≤ 2 * (|m| + α * D.hi + 1) := by
  intro θ hθ
  have h := Mw3_bdd (D := D) (s := s) (m := m) (r := r) hα hα1 θ hθ
  have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
  have h1 : α * θ ≤ α * D.hi := mul_le_mul_of_nonneg_left hθ.2 hα.le
  have h2 : 0 ≤ α * θ := mul_nonneg hα.le h0
  unfold cw3
  rw [abs_le] at h ⊢
  constructor <;> linarith [abs_nonneg m]

lemma lagr_pointwise3 {α η s m r : ℝ} {Q U : ℝ → ℝ} (hs : s ∈ Icc D.lo D.hi) {θ : ℝ}
    (hθ : θ ∈ Icc D.lo D.hi) (E : ℝ → ℝ) :
    α * θ * Q θ + (1 - α) * U θ =
      Mw3 α s m r θ * E θ + η * (cw3 α s m r θ * (θ - s)) - Mw3 α s m r θ * (E θ - Q θ)
        - (Mw3 α s m r θ - α * θ) * (Q θ - U θ) - Gw η s D.hi U θ * cw3 α s m r θ
        + U s * cw3 α s m r θ := by
  by_cases h : θ < s
  · rw [cw3_of_lt h, Gw_of_le hs h.le]
    simp only [Mw3, h, if_true]; ring
  · push Not at h
    rw [Gw_of_mem ⟨h, hθ.2⟩]
    unfold cw3; ring

end SMInfra

-- ==== Q4b

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

/-! ## The Bernstein-sum polynomial behind `Q_E` and its derivative -/

noncomputable def Bpoly (m K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range K, (m.choose j : ℝ) * (1 - x) ^ j * x ^ (m - j)

noncomputable def Tder (m K : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) * ((m - 1).choose (K - 1) : ℝ) * (1 - x) ^ (K - 1) * x ^ (m - K)

lemma Bpoly_hasDerivAt_aux (K : ℕ) : ∀ (d : ℕ) (x : ℝ),
    HasDerivAt (Bpoly (K + d + 1) (K + 1))
      (((K + d + 1 : ℕ) : ℝ) * ((K + d).choose K : ℝ) * (1 - x) ^ K * x ^ d) x := by
  induction K with
  | zero =>
    intro d x
    have h : Bpoly (0 + d + 1) (0 + 1) = fun y => y ^ (d + 1) := by
      funext y; simp [Bpoly]
    rw [h]
    exact (hasDerivAt_pow (d + 1) x).congr_deriv (by first | simp | (simp; ring) | (push_cast; ring))
  | succ K ih =>
    intro d x
    have h1 := ih (d + 1) x
    rw [show K + (d + 1) + 1 = K + d + 2 by omega, show K + (d + 1) = K + d + 1 by omega] at h1
    rw [show K + 1 + d + 1 = K + d + 2 by omega, show K + 1 + d = K + d + 1 by omega]
    have hfun : Bpoly (K + d + 2) (K + 1 + 1) = fun y => Bpoly (K + d + 2) (K + 1) y +
        ((K + d + 2).choose (K + 1) : ℝ) * ((1 - y) ^ (K + 1) * y ^ (d + 1)) := by
      funext y
      simp only [Bpoly]
      rw [Finset.sum_range_succ, show K + d + 2 - (K + 1) = d + 1 by omega]
      ring
    rw [hfun]
    have ha : HasDerivAt (fun y : ℝ => (1 - y) ^ (K + 1)) (((K + 1 : ℕ) : ℝ) * (1 - x) ^ K * (-1)) x := by
      have := ((hasDerivAt_id x).const_sub 1).fun_pow (K + 1)
      exact this.congr_deriv (by simp)
    have hb : HasDerivAt (fun y : ℝ => y ^ (d + 1)) (((d + 1 : ℕ) : ℝ) * x ^ d) x :=
      (hasDerivAt_pow (d + 1) x).congr_deriv (by simp)
    have h2 := (ha.fun_mul hb).const_mul ((K + d + 2).choose (K + 1) : ℝ)
    refine (h1.add h2).congr_deriv ?_
    have e1 : ((K + d + 2 : ℕ) : ℝ) * ((K + d + 1).choose K : ℝ) =
        ((K + d + 2).choose (K + 1) : ℝ) * ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (K + d + 1) K
    have e2 : ((K + d + 1).choose (K + 1) : ℝ) * ((K + d + 2 : ℕ) : ℝ) =
        ((K + d + 2).choose (K + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
      have := Nat.choose_mul_succ_eq (K + d + 1) (K + 1)
      rw [show K + d + 1 + 1 - (K + 1) = d + 1 by omega] at this
      exact_mod_cast this
    push_cast at e1 e2 ⊢
    linear_combination ((1 - x) ^ K * x ^ (d + 1)) * e1 - ((1 - x) ^ (K + 1) * x ^ d) * e2

lemma Bpoly_hasDerivAt {m K : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m) (x : ℝ) :
    HasDerivAt (Bpoly m K) (Tder m K x) x := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = K' + d + 1 := ⟨m - (K' + 1), by omega⟩
  have := Bpoly_hasDerivAt_aux K' d x
  refine this.congr_deriv ?_
  simp only [Tder, show K' + d + 1 - 1 = K' + d by omega, show K' + 1 - 1 = K' by omega,
    show K' + d + 1 - (K' + 1) = d by omega]

lemma Tder_nonneg {m K : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ Tder m K x := by
  unfold Tder
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have := pow_nonneg h1 (K - 1)
  have := pow_nonneg hx.1 (m - K)
  positivity

lemma Bpoly_monotoneOn {m K : ℕ} (hK : 1 ≤ K) (hKm : K ≤ m) :
    MonotoneOn (Bpoly m K) (Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact fun x _ => (Bpoly_hasDerivAt hK hKm x).continuousAt.continuousWithinAt
  · exact fun x _ => (Bpoly_hasDerivAt hK hKm x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(Bpoly_hasDerivAt hK hKm x).deriv]
    exact Tder_nonneg ⟨hx.1.le, hx.2.le⟩

variable {D : ValueDist}

lemma QE_eq_Bpoly (n k : ℕ) (θ : ℝ) : QE D n k θ = Bpoly (n - 1) k (D.cdf θ) := rfl

lemma QE_mono {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : Monotone (QE D n k) := by
  intro x y hxy
  rw [QE_eq_Bpoly, QE_eq_Bpoly]
  exact Bpoly_monotoneOn hk (by omega) ⟨cdf_nonneg D x, cdf_le_one D x⟩
    ⟨cdf_nonneg D y, cdf_le_one D y⟩ (cdf_mono D hxy)

lemma QE_le_one' {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (θ : ℝ) : QE D n k θ ≤ 1 := by
  have h1 : QE D n k θ ≤ QE D n k (max θ D.hi) := QE_mono hk hkn (le_max_left _ _)
  have h2 : QE D n k (max θ D.hi) = 1 := by
    rw [QE_eq_Bpoly]
    have : D.cdf (max θ D.hi) = 1 := le_antisymm (cdf_le_one D _)
      (by rw [← cdf_hi D]; exact cdf_mono D (le_max_right _ _))
    have h3 : Bpoly (n - 1) k (D.cdf D.hi) = 1 := by rw [← QE_eq_Bpoly, QE_hi hk]
    rw [this]; rw [cdf_hi D] at h3; exact h3
  linarith

/-- the cdf has derivative `f θ` at interior points where `f` is continuous -/
lemma cdf_hasDerivAt {θ : ℝ} (hθ : θ ∈ Ioo D.lo D.hi) (hf : ContinuousAt D.f θ) :
    HasDerivAt D.cdf (D.f θ) θ := by
  have hII : IntervalIntegrable D.f volume D.lo θ := f_ii D le_rfl hθ.1.le hθ.2.le
  have hmeas : StronglyMeasurableAtFilter D.f (𝓝 θ) volume :=
    D.f_measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  have h := intervalIntegral.integral_hasDerivAt_right hII hmeas hf
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with y hy
  exact cdf_eq_integral D ⟨hy.1.le, hy.2.le⟩

/-- **Derivative of `Q_E`** (arXiv:2603.04173v1, p. 37). -/
lemma QE_hasDerivAt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {θ : ℝ} (hθ : θ ∈ Ioo D.lo D.hi)
    (hf : ContinuousAt D.f θ) :
    HasDerivAt (QE D n k) (D.f θ * Tder (n - 1) k (D.cdf θ)) θ := by
  have h := (Bpoly_hasDerivAt (m := n - 1) hk (by omega) (D.cdf θ)).comp θ (cdf_hasDerivAt hθ hf)
  rw [mul_comm]
  exact h

end SMInfra

-- ==== B1

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma Icc_hi_ae (θ : ℝ) : (Icc θ D.hi : Set ℝ) =ᵐ[D.law] (Ioi θ : Set ℝ) := by
  have hu : (Iic D.hi : Set ℝ) =ᵐ[D.law] (univ : Set ℝ) := by
    rw [ae_eq_univ, compl_Iic]
    exact measure_mono_null (fun x hx => fun h => absurd h.2 (not_le.2 hx)) (law_compl D)
  have h1 : (Ici θ ∩ Iic D.hi : Set ℝ) =ᵐ[D.law] (Ioi θ ∩ univ : Set ℝ) :=
    (Ioi_ae_eq_Ici (μ := D.law)).symm.inter hu
  rw [Ici_inter_Iic, inter_univ] at h1
  exact h1

lemma setIntegral_Icc_hi {g : ℝ → ℝ} (hg : Integrable g D.law) (θ : ℝ) :
    ∫ t in Icc θ D.hi, g t ∂D.law = ∫ t, g t ∂D.law - ∫ t in Iic θ, g t ∂D.law := by
  have h1 : ∫ t in Iic θ, g t ∂D.law + ∫ t in (Iic θ)ᶜ, g t ∂D.law = ∫ t, g t ∂D.law :=
    integral_add_compl measurableSet_Iic hg
  rw [compl_Iic] at h1
  rw [setIntegral_congr_set (Icc_hi_ae θ)]
  linarith

/-- the feasibility slack `Sl(θ) = ∫_θ^θ̄ (Q_E − Q) dF` -/
noncomputable def Slk (D : ValueDist) (n k : ℕ) (Q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  cumAlloc D (QE D n k) θ - cumAlloc D Q θ

lemma Slk_eq {n k : ℕ} {Q : ℝ → ℝ} (hQ : Integrable Q D.law) (θ : ℝ) :
    Slk D n k Q θ = ∫ t in Icc θ D.hi, (QE D n k t - Q t) ∂D.law := by
  unfold Slk cumAlloc
  rw [integral_sub (integrable_of_contOn (QE_continuous n k).continuousOn).integrableOn hQ.integrableOn]

lemma Slk_continuous {n k : ℕ} {Q : ℝ → ℝ} (hQ : Integrable Q D.law) : Continuous (Slk D n k Q) := by
  have hE : Integrable (QE D n k) D.law := integrable_of_contOn (QE_continuous n k).continuousOn
  have : Slk D n k Q = fun θ => (∫ t, QE D n k t ∂D.law - ∫ t in Iic θ, QE D n k t ∂D.law) -
      (∫ t, Q t ∂D.law - ∫ t in Iic θ, Q t ∂D.law) := by
    funext θ; unfold Slk cumAlloc; rw [setIntegral_Icc_hi hE, setIntegral_Icc_hi hQ]
  rw [this]
  exact (continuous_const.sub (primitive_continuous hE)).sub (continuous_const.sub (primitive_continuous hQ))

lemma Slk_hi {n k : ℕ} (Q : ℝ → ℝ) : Slk D n k Q D.hi = 0 := by
  unfold Slk cumAlloc
  rw [Icc_self, setIntegral_measure_zero _ (measure_singleton _),
    setIntegral_measure_zero _ (measure_singleton _), sub_self]

lemma Slk_sub {n k : ℕ} {Q : ℝ → ℝ} (hQ : Integrable Q D.law) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ D.hi) :
    Slk D n k Q x - Slk D n k Q y = ∫ t in Ico x y, (QE D n k t - Q t) ∂D.law := by
  have hg : Integrable (fun t => QE D n k t - Q t) D.law :=
    (integrable_of_contOn (QE_continuous n k).continuousOn).sub hQ
  rw [Slk_eq hQ, Slk_eq hQ]
  have hU : Icc x D.hi = Ico x y ∪ Icc y D.hi := (Ico_union_Icc_eq_Icc hxy hy).symm
  rw [hU, setIntegral_union (Set.disjoint_left.2 fun t ht ht' => absurd ht'.1 (not_le.2 ht.2))
    measurableSet_Icc hg.integrableOn hg.integrableOn]
  ring

end SMInfra

-- ==== B2

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

section Slack
variable {n k : ℕ} {Q : ℝ → ℝ} (hk : 1 ≤ k) (hkn : k < n)
  (hQr : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q θ ∧ Q θ ≤ 1) (hQm : MonotoneOn Q (Icc D.lo D.hi))
  (hcif : CIF D n k Q)
include hk hkn hQr hQm hcif

lemma Slk_nonneg {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) : 0 ≤ Slk D n k Q θ := by
  have := hcif θ hθ; unfold Slk; linarith

lemma law_real_Ico_pos {x y : ℝ} (hx : D.lo ≤ x) (hxy : x < y) (hy : y ≤ D.hi) :
    0 < D.law.real (Ico x y) := by
  rw [Measure.real]
  exact ENNReal.toReal_pos (law_Ico_pos (D := D) hx hxy hy).ne' (measure_ne_top _ _)

/-- (K2) where the constraint binds, allocations to the right are at least `Q_E` there. -/
lemma Slk_zero_right {x y : ℝ} (hx : D.lo ≤ x) (hxy : x < y) (hy : y ≤ D.hi)
    (h0 : Slk D n k Q x = 0) : QE D n k x ≤ Q y := by
  by_contra hcon; push Not at hcon
  have hQi := Q_integrable hQm hQr
  have hsub := Slk_sub (n := n) (k := k) hQi hxy.le hy
  have hpos : 0 < ∫ t in Ico x y, (QE D n k t - Q t) ∂D.law := by
    have h1 : (QE D n k x - Q y) * D.law.real (Ico x y) ≤ ∫ t in Ico x y, (QE D n k t - Q t) ∂D.law := by
      have := setIntegral_mono_on (s := Ico x y) (μ := D.law)
        (f := fun _ => QE D n k x - Q y) (g := fun t => QE D n k t - Q t)
        (integrableOn_const (C := QE D n k x - Q y) (by simp))
        ((integrable_of_contOn (QE_continuous n k).continuousOn).sub hQi).integrableOn
        measurableSet_Ico (fun t ht => by
          have h1 := QE_mono (D := D) hk hkn ht.1
          have h2 := hQm ⟨hx.trans ht.1, ht.2.le.trans hy⟩ ⟨hx.trans hxy.le, hy⟩ ht.2.le
          show QE D n k x - Q y ≤ QE D n k t - Q t
          linarith)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    have := mul_pos (sub_pos.2 hcon) (law_real_Ico_pos hk hkn hQr hQm hcif hx hxy hy)
    linarith
  have := Slk_nonneg hk hkn hQr hQm hcif ⟨hx.trans hxy.le, hy⟩
  linarith

/-- (K3) where the constraint binds, allocations to the left are at most `Q_E` there. -/
lemma Slk_zero_left {x y : ℝ} (hx : D.lo ≤ x) (hxy : x < y) (hy : y ≤ D.hi)
    (h0 : Slk D n k Q y = 0) : Q x ≤ QE D n k y := by
  by_contra hcon; push Not at hcon
  have hQi := Q_integrable hQm hQr
  have hsub := Slk_sub (n := n) (k := k) hQi hxy.le hy
  have hneg : ∫ t in Ico x y, (QE D n k t - Q t) ∂D.law < 0 := by
    have h1 : ∫ t in Ico x y, (QE D n k t - Q t) ∂D.law ≤ (QE D n k y - Q x) * D.law.real (Ico x y) := by
      have := setIntegral_mono_on (s := Ico x y) (μ := D.law)
        (g := fun _ => QE D n k y - Q x) (f := fun t => QE D n k t - Q t)
        ((integrable_of_contOn (QE_continuous n k).continuousOn).sub hQi).integrableOn
        (integrableOn_const (C := QE D n k y - Q x) (by simp))
        measurableSet_Ico (fun t ht => by
          have h1 := QE_mono (D := D) hk hkn ht.2.le
          have h2 := hQm ⟨hx, hxy.le.trans hy⟩ ⟨hx.trans ht.1, ht.2.le.trans hy⟩ ht.1
          show QE D n k t - Q t ≤ QE D n k y - Q x
          linarith)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    have := mul_pos (sub_pos.2 hcon) (law_real_Ico_pos hk hkn hQr hQm hcif hx hxy hy)
    nlinarith
  have := Slk_nonneg hk hkn hQr hQm hcif ⟨hx, hxy.le.trans hy⟩
  linarith

/-- (K4) on an open interval where the constraint binds, `Q = Q_E`. -/
lemma Slk_zero_eq {a b : ℝ} (ha : D.lo ≤ a) (hb : b ≤ D.hi)
    (h0 : ∀ x ∈ Ioo a b, Slk D n k Q x = 0) {t : ℝ} (ht : t ∈ Ioo a b) : Q t = QE D n k t := by
  have hE := (QE_continuous (D := D) n k).continuousAt (x := t)
  apply le_antisymm
  · by_contra hcon; push Not at hcon
    have h1 : ∀ᶠ t' in 𝓝[>] t, QE D n k t' < Q t :=
      (hE.eventually (gt_mem_nhds hcon)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t', h1, h2⟩ := (h1.and (Ioo_mem_nhdsGT ht.2)).exists
    have := Slk_zero_left hk hkn hQr hQm hcif (by linarith [ht.1]) h2.1 (by linarith [h2.2])
      (h0 t' ⟨by linarith [ht.1, h2.1], h2.2⟩)
    linarith
  · by_contra hcon; push Not at hcon
    have h1 : ∀ᶠ t' in 𝓝[<] t, Q t < QE D n k t' :=
      (hE.eventually (lt_mem_nhds hcon)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t', h1, h2⟩ := (h1.and (Ioo_mem_nhdsLT ht.1)).exists
    have := Slk_zero_right hk hkn hQr hQm hcif (by linarith [h2.1]) h2.2 (by linarith [ht.2])
      (h0 t' ⟨h2.1, by linarith [ht.2, h2.2]⟩)
    linarith

/-- left end of the slack component -/
lemma slack_left {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) (hpos : 0 < Slk D n k Q θ)
    (hlo : Slk D n k Q D.lo = 0) :
    ∃ c, D.lo ≤ c ∧ c < θ ∧ Slk D n k Q c = 0 ∧ ∀ x ∈ Ioc c θ, 0 < Slk D n k Q x := by
  have hQi := Q_integrable hQm hQr
  set A := {x | x ∈ Icc D.lo θ ∧ Slk D n k Q x = 0} with hA
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_eq (Slk_continuous hQi) continuous_const)
  have hAne : A.Nonempty := ⟨D.lo, ⟨le_rfl, hθ.1⟩, hlo⟩
  have hAb : BddAbove A := ⟨θ, fun x hx => hx.1.2⟩
  have hcA := hAc.csSup_mem hAne hAb
  set c := sSup A
  have hcθ : c < θ := lt_of_le_of_ne hcA.1.2 (fun h => by rw [h] at hcA; linarith [hcA.2])
  refine ⟨c, hcA.1.1, hcθ, hcA.2, fun x hx => ?_⟩
  rcases (Slk_nonneg hk hkn hQr hQm hcif ⟨hcA.1.1.trans hx.1.le, hx.2.trans hθ.2⟩).lt_or_eq with h | h
  · exact h
  · have : x ≤ c := le_csSup hAb ⟨⟨hcA.1.1.trans hx.1.le, hx.2⟩, h.symm⟩
    linarith [hx.1]

/-- right end of the slack component -/
lemma slack_right {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) (hpos : 0 < Slk D n k Q θ) :
    ∃ d, θ < d ∧ d ≤ D.hi ∧ Slk D n k Q d = 0 ∧ ∀ x ∈ Ico θ d, 0 < Slk D n k Q x := by
  have hQi := Q_integrable hQm hQr
  set A := {x | x ∈ Icc θ D.hi ∧ Slk D n k Q x = 0} with hA
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_eq (Slk_continuous hQi) continuous_const)
  have hAne : A.Nonempty := ⟨D.hi, ⟨hθ.2, le_rfl⟩, Slk_hi Q⟩
  have hAb : BddBelow A := ⟨θ, fun x hx => hx.1.1⟩
  have hdA := hAc.csInf_mem hAne hAb
  set d := sInf A
  have hθd : θ < d := lt_of_le_of_ne hdA.1.1 (fun h => by rw [← h] at hdA; linarith [hdA.2])
  refine ⟨d, hθd, hdA.1.2, hdA.2, fun x hx => ?_⟩
  rcases (Slk_nonneg hk hkn hQr hQm hcif ⟨hθ.1.trans hx.1, hx.2.le.trans hdA.1.2⟩).lt_or_eq with h | h
  · exact h
  · have : d ≤ x := csInf_le hAb ⟨⟨hx.1, hx.2.le.trans hdA.1.2⟩, h.symm⟩
    linarith [hx.2]

end Slack

end SMInfra

-- ==== S1

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-- an admissible upward perturbation of `Q`, strictly positive on an interval, contradicts
optimality: the objective gains at least `α ∫ θ (Q' − Q)` -/
lemma improve_contra {η α : ℝ} {n k : ℕ} (hη : 0 < η) (hα : α ∈ Ioo (0:ℝ) 1) {Q U Q' : ℝ → ℝ}
    (hopt : IsOptimal D η α n k Q U)
    (hQ'r : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q' θ ∧ Q' θ ≤ 1) (hQ'm : MonotoneOn Q' (Icc D.lo D.hi))
    (hQ'c : CIF D n k Q') (hge : ∀ θ ∈ Icc D.lo D.hi, Q θ ≤ Q' θ)
    {a b δ : ℝ} (ha : D.lo < a) (hab : a < b) (hb : b ≤ D.hi) (hδ : 0 < δ)
    (hgap : ∀ θ ∈ Icc a b, Q θ + δ ≤ Q' θ) : False := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, hmax⟩ := hopt
  have hQ'0 : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q' θ := fun θ hθ => (hQ'r θ hθ).1
  have hIC' := ubar_IC hη hQ'0 hQ'm
  have hle := hmax Q' (Ubar D η Q') ⟨hQ'r, hQ'm, hQ'c, hIC'⟩
  have hUle : ∀ θ ∈ Icc D.lo D.hi, U θ ≤ Ubar D η Q' θ := fun θ hθ =>
    le_ubar hθ.1 (fun t ht => by
      have htI : t ∈ Icc D.lo D.hi := ⟨ht.1, ht.2.trans hθ.2⟩
      have h1 := (hIC.1 t htI θ hθ ht.2).2
      have h2 := hIC.2.1 t htI
      have h3 := hge t htI
      linarith)
  have hA := (thetaQ_integrable hQm hQr).const_mul α
  have hA' := (thetaQ_integrable hQ'm hQ'r).const_mul α
  have hUi := (U_integrable hIC).const_mul (1 - α)
  have hUi' := (U_integrable hIC').const_mul (1 - α)
  have h0 : Integrable (fun θ => α * θ * Q θ + (1 - α) * U θ) D.law :=
    (hA.add hUi).congr (ae_of_all _ fun θ => by simp only [Pi.add_apply]; ring)
  have h1 : Integrable (fun θ => α * θ * Q' θ + (1 - α) * Ubar D η Q' θ) D.law :=
    (hA'.add hUi').congr (ae_of_all _ fun θ => by simp only [Pi.add_apply]; ring)
  have ha0 : 0 < a := lt_of_le_of_lt D.lo_nonneg ha
  set g : ℝ → ℝ := (Icc a b).indicator (fun _ => α * a * δ) with hg
  have hgi : Integrable g D.law := (integrable_const _).indicator measurableSet_Icc
  have hdiff : obj D α Q' (Ubar D η Q') - obj D α Q U =
      ∫ θ, ((α * θ * Q' θ + (1 - α) * Ubar D η Q' θ) -
        (α * θ * Q θ + (1 - α) * U θ)) ∂D.law := by
    unfold obj
    rw [← integral_sub h1 h0]
  have hgle : ∫ θ, g θ ∂D.law ≤ ∫ θ, ((α * θ * Q' θ + (1 - α) * Ubar D η Q' θ) -
        (α * θ * Q θ + (1 - α) * U θ)) ∂D.law := by
    apply integral_mono_ae hgi (h1.sub h0)
    filter_upwards [ae_mem D] with θ hθ
    have hθ0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
    have hu := hUle θ hθ
    have hu' : (1 - α) * U θ ≤ (1 - α) * Ubar D η Q' θ :=
      mul_le_mul_of_nonneg_left hu (by linarith [hα.2])
    have hq := hge θ hθ
    have hq' : α * (θ * Q θ) ≤ α * (θ * Q' θ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hθ0) hα.1.le
    by_cases hm : θ ∈ Icc a b
    · rw [hg, indicator_of_mem hm]
      have h5 := hgap θ hm
      have h6 : a * δ ≤ θ * (Q' θ - Q θ) := mul_le_mul hm.1 (by linarith) hδ.le hθ0
      have h7 : α * (a * δ) ≤ α * (θ * (Q' θ - Q θ)) := mul_le_mul_of_nonneg_left h6 hα.1.le
      have h8 : α * (θ * (Q' θ - Q θ)) = α * θ * Q' θ - α * θ * Q θ := by ring
      have h9 : α * (a * δ) = α * a * δ := by ring
      show α * a * δ ≤ _
      simp only [Pi.sub_apply]
      linarith
    · rw [hg, indicator_of_notMem hm]
      have h8 : α * (θ * Q θ) = α * θ * Q θ := by ring
      have h9 : α * (θ * Q' θ) = α * θ * Q' θ := by ring
      show (0:ℝ) ≤ _
      simp only [Pi.sub_apply]
      linarith
  have hgpos : 0 < ∫ θ, g θ ∂D.law := by
    rw [hg, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    apply mul_pos
    · rw [Measure.real]; exact ENNReal.toReal_pos (law_Icc_pos ha.le hab hb).ne' (measure_ne_top _ _)
    · have := hα.1; positivity
  linarith

section Pert
variable {n k : ℕ} {Q Q' : ℝ → ℝ}

lemma cif_of_le (hQi : Integrable Q D.law) (hQ'i : Integrable Q' D.law)
    (h : ∀ θ ∈ Icc D.lo D.hi, ∫ t in Icc θ D.hi, (Q' t - Q t) ∂D.law ≤ Slk D n k Q θ) :
    CIF D n k Q' := by
  intro θ hθ
  have := h θ hθ
  rw [integral_sub hQ'i.integrableOn hQi.integrableOn] at this
  unfold Slk cumAlloc at this
  unfold cumAlloc
  linarith

lemma int_le_eps (hQi : Integrable Q D.law) (hQ'i : Integrable Q' D.law) {ε θ : ℝ}
    (hθ : D.lo ≤ θ) (hε : 0 ≤ ε) (hg : ∀ t ∈ Icc D.lo D.hi, Q' t - Q t ≤ ε) :
    ∫ t in Icc θ D.hi, (Q' t - Q t) ∂D.law ≤ ε := by
  calc ∫ t in Icc θ D.hi, (Q' t - Q t) ∂D.law ≤ ∫ t in Icc θ D.hi, ε ∂D.law :=
        setIntegral_mono_on (hQ'i.sub hQi).integrableOn (integrableOn_const (by simp))
          measurableSet_Icc (fun t ht => hg t ⟨hθ.trans ht.1, ht.2⟩)
    _ = D.law.real (Icc θ D.hi) * ε := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right measureReal_le_one hε
    _ = ε := one_mul ε

end Pert

/-- integral over `Icc θ hi` split at `z` -/
lemma int_split {g : ℝ → ℝ} (hg : Integrable g D.law) {θ z : ℝ} (hθz : θ ≤ z) (hz : z ≤ D.hi) :
    ∫ t in Icc θ D.hi, g t ∂D.law = ∫ t in Ico θ z, g t ∂D.law + ∫ t in Icc z D.hi, g t ∂D.law := by
  have hU : Icc θ D.hi = Ico θ z ∪ Icc z D.hi := (Ico_union_Icc_eq_Icc hθz hz).symm
  rw [hU, setIntegral_union (Set.disjoint_left.2 fun t ht ht' => absurd ht'.1 (not_le.2 ht.2))
    measurableSet_Icc hg.integrableOn hg.integrableOn]

/-- **(ĉIF) binds at the bottom type**: at an optimum `∫ Q dF = ∫ Q_E dF`. -/
theorem cif_binds_lo {n k : ℕ} {η α : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Ioo (0:ℝ) 1) {Q U : ℝ → ℝ} (hopt : IsOptimal D η α n k Q U) :
    Slk D n k Q D.lo = 0 := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id hopt
  have hQi := Q_integrable hQm hQr
  have hloI : D.lo ∈ Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩
  rcases (Slk_nonneg hk hkn hQr hQm hcif hloI).lt_or_eq with hpos | h
  swap
  · exact h.symm
  exfalso
  obtain ⟨z, hlz, hzhi, hz0, hzpos⟩ := slack_right hk hkn hQr hQm hcif hloI hpos
  by_cases hA : ∃ x1 x2, D.lo < x1 ∧ x1 < x2 ∧ x2 < z ∧ Q x1 < Q x2
  · obtain ⟨x1, x2, h1, h12, h2z, hQ12⟩ := hA
    obtain ⟨y, hy, hymin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (h1.le.trans h12.le)) (Slk_continuous (n := n) (k := k) hQi).continuousOn
    have hδ : 0 < Slk D n k Q y := hzpos y ⟨hy.1, hy.2.trans_lt h2z⟩
    set c := Q x2 with hc
    set ε := min (Slk D n k Q y) 1 with hεdef
    have hε0 : 0 < ε := lt_min hδ one_pos
    have hε1 : ε ≤ 1 := min_le_right _ _
    set Q' : ℝ → ℝ := fun θ => Q θ + ε * max (c - Q θ) 0 with hQ'
    have hx1I : x1 ∈ Icc D.lo D.hi := ⟨h1.le, (h12.trans h2z).le.trans hzhi⟩
    have hx2I : x2 ∈ Icc D.lo D.hi := ⟨h1.le.trans h12.le, h2z.le.trans hzhi⟩
    have hc1 := hQr x2 hx2I
    have hQ'r : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q' θ ∧ Q' θ ≤ 1 := by
      intro θ hθ
      have := hQr θ hθ
      have hm : 0 ≤ max (c - Q θ) 0 := le_max_right _ _
      constructor
      · simp only [Q']; nlinarith
      · simp only [Q']
        rcases le_total (c - Q θ) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; nlinarith
    have hQ'm : MonotoneOn Q' (Icc D.lo D.hi) := by
      intro θ hθ θ' hθ' hle
      have hq := hQm hθ hθ' hle
      simp only [Q']
      rcases le_total (c - Q θ') 0 with h' | h'
      · rw [max_eq_right h']
        rcases le_total (c - Q θ) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; nlinarith
      · have h : 0 ≤ c - Q θ := by linarith
        rw [max_eq_left h, max_eq_left h']; nlinarith
    have hQ'i := Q_integrable hQ'm hQ'r
    have hg0 : ∀ t ∈ Icc D.lo D.hi, Q' t - Q t ≤ ε := by
      intro t ht; simp only [Q']
      have := hQr t ht
      rcases le_total (c - Q t) 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; nlinarith
    have hcif' : CIF D n k Q' := by
      apply cif_of_le hQi hQ'i
      intro θ hθ
      by_cases hθx : θ ≤ x2
      · exact (int_le_eps hQi hQ'i hθ.1 hε0.le hg0).trans
          ((min_le_left _ _).trans (hymin ⟨hθ.1, hθx⟩))
      · push Not at hθx
        rw [setIntegral_eq_zero_of_forall_eq_zero (fun t ht => ?_)]
        · exact Slk_nonneg hk hkn hQr hQm hcif hθ
        · simp only [Q']
          have : c ≤ Q t := hQm hx2I ⟨hθ.1.trans ht.1, ht.2⟩ (hθx.le.trans ht.1)
          rw [max_eq_right (by linarith)]; ring
    refine improve_contra hη hα hopt hQ'r hQ'm hcif' (fun θ hθ => ?_)
      (a := (D.lo + x1) / 2) (b := x1) (δ := ε * (c - Q x1)) (by linarith) (by linarith)
      hx1I.2 (mul_pos hε0 (by linarith)) (fun θ hθ => ?_)
    · simp only [Q']; nlinarith [le_max_right (c - Q θ) 0]
    · simp only [Q']
      have hθI : θ ∈ Icc D.lo D.hi := ⟨by linarith [hθ.1], hθ.2.trans hx1I.2⟩
      have : Q θ ≤ Q x1 := hQm hθI hx1I hθ.2
      rw [max_eq_left (by linarith)]; nlinarith
  · push Not at hA
    set m := (D.lo + z) / 2 with hm
    have hlm : D.lo < m := by linarith
    have hmz : m < z := by linarith
    set q := Q m with hq
    have hmI : m ∈ Icc D.lo D.hi := ⟨hlm.le, hmz.le.trans hzhi⟩
    have hconst : ∀ θ ∈ Ioo D.lo z, Q θ = q := by
      intro θ hθ
      have hθI : θ ∈ Icc D.lo D.hi := ⟨hθ.1.le, hθ.2.le.trans hzhi⟩
      rcases lt_trichotomy θ m with h | h | h
      · exact le_antisymm (hQm hθI hmI h.le) (hA θ m hθ.1 h hmz)
      · rw [h]
      · exact le_antisymm (hA m θ hlm h hθ.2) (hQm hmI hθI h.le)
    have hzI : z ∈ Icc D.lo D.hi := ⟨hlz.le, hzhi⟩
    have hEi : Integrable (QE D n k) D.law := integrable_of_contOn (QE_continuous n k).continuousOn
    have hEz : q < QE D n k z := by
      by_contra hcon; push Not at hcon
      have hsub := Slk_sub (n := n) (k := k) hQi hmz.le hzhi
      have hle : ∫ t in Ico m z, (QE D n k t - Q t) ∂D.law ≤ 0 := by
        apply setIntegral_nonpos measurableSet_Ico
        intro t ht
        have := hconst t ⟨hlm.trans_le ht.1, ht.2⟩
        have := QE_mono (D := D) hk hkn ht.2.le
        linarith
      have := hzpos m ⟨hlm.le, hmz⟩
      linarith
    set ε0 := (QE D n k z - q) / 2 with hε0def
    have hε0 : 0 < ε0 := by linarith
    have hev : ∀ᶠ t in 𝓝 z, q + ε0 < QE D n k t :=
      (QE_continuous (D := D) n k).continuousAt.eventually (lt_mem_nhds (by linarith))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set w := max (z - r / 2) m with hw
    have hwz : w < z := max_lt (by linarith) hmz
    have hmw : m ≤ w := le_max_right _ _
    have hwI : D.lo ≤ w := hlm.le.trans hmw
    obtain ⟨y, hy, hymin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 hwI) (Slk_continuous (n := n) (k := k) hQi).continuousOn
    have hδ : 0 < Slk D n k Q y := hzpos y ⟨hy.1, hy.2.trans_lt hwz⟩
    set ε := min (Slk D n k Q y) ε0 with hεdef
    have hε0' : 0 < ε := lt_min hδ hε0
    have hεε0 : ε ≤ ε0 := min_le_right _ _
    have hE1 : QE D n k z ≤ 1 := QE_le_one' (D := D) hk hkn z
    set Q' : ℝ → ℝ := fun θ => if θ ≤ z then max (Q θ) (min (q + ε) (Q θ + ε)) else Q θ with hQ'
    have hQ'in : ∀ θ ∈ Ioo D.lo z, Q' θ = q + ε := by
      intro θ hθ
      simp only [Q', if_pos hθ.2.le, hconst θ hθ, min_self]
      exact max_eq_right (by linarith)
    have hQ'r : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q' θ ∧ Q' θ ≤ 1 := by
      intro θ hθ
      have := hQr θ hθ
      simp only [Q']
      split_ifs
      · constructor
        · exact le_max_of_le_left this.1
        · exact max_le this.2 ((min_le_left _ _).trans (by linarith))
      · exact this
    have hQ'm : MonotoneOn Q' (Icc D.lo D.hi) := by
      intro θ hθ θ' hθ' hle
      have hqq := hQm hθ hθ' hle
      simp only [Q']
      split_ifs with h1 h2 h2
      · exact max_le_max hqq (min_le_min le_rfl (by linarith))
      · push Not at h2
        have := Slk_zero_right hk hkn hQr hQm hcif hlz.le h2 hθ'.2 hz0
        exact max_le hqq ((min_le_left _ _).trans (by linarith))
      · exact absurd (hle.trans h2) h1
      · exact hqq
    have hQ'i := Q_integrable hQ'm hQ'r
    have hge : ∀ θ ∈ Icc D.lo D.hi, Q θ ≤ Q' θ := by
      intro θ _; simp only [Q']; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hg0 : ∀ t ∈ Icc D.lo D.hi, Q' t - Q t ≤ ε := by
      intro t _; simp only [Q']; split_ifs
      · have : max (Q t) (min (q + ε) (Q t + ε)) ≤ Q t + ε :=
          max_le (by linarith) (min_le_right _ _)
        linarith
      · linarith
    have hzero : ∀ t, z < t → Q' t - Q t = 0 := by
      intro t ht; simp only [Q', if_neg (not_le.2 ht)]; ring
    have hcif' : CIF D n k Q' := by
      apply cif_of_le hQi hQ'i
      intro θ hθ
      by_cases hθw : θ ≤ w
      · exact (int_le_eps hQi hQ'i hθ.1 hε0'.le hg0).trans
          ((min_le_left _ _).trans (hymin ⟨hθ.1, hθw⟩))
      push Not at hθw
      by_cases hθz : z < θ
      · rw [setIntegral_eq_zero_of_forall_eq_zero (fun t ht => hzero t (hθz.trans_le ht.1))]
        exact Slk_nonneg hk hkn hQr hQm hcif hθ
      push Not at hθz
      rw [int_split (g := fun t => Q' t - Q t) (hQ'i.sub hQi) hθz hzhi]
      have h2 : ∫ t in Icc z D.hi, (Q' t - Q t) ∂D.law = 0 := by
        rw [setIntegral_congr_set (Icc_hi_ae z)]
        exact setIntegral_eq_zero_of_forall_eq_zero (fun t ht => hzero t ht)
      rw [h2, add_zero]
      have hsub := Slk_sub (n := n) (k := k) hQi hθz hzhi
      rw [hz0, sub_zero] at hsub
      rw [hsub]
      apply setIntegral_mono_on (hQ'i.sub hQi).integrableOn (hEi.sub hQi).integrableOn
        measurableSet_Ico
      intro t ht
      have htI : t ∈ Ioo D.lo z := ⟨hlm.trans_le (hmw.trans (hθw.le.trans ht.1)), ht.2⟩
      simp only [Pi.sub_apply]
      rw [hQ'in t htI, hconst t htI]
      have : dist t z < r := by
        rw [Real.dist_eq, abs_lt]
        have : z - r / 2 ≤ w := le_max_left _ _
        constructor <;> linarith [ht.1, ht.2]
      have := hball this
      linarith
    refine improve_contra hη hα hopt hQ'r hQ'm hcif' hge
      (a := (D.lo + m) / 2) (b := m) (δ := ε) (by linarith) (by linarith)
      hmI.2 hε0' (fun θ hθ => ?_)
    have htI : θ ∈ Ioo D.lo z := ⟨by linarith [hθ.1], hθ.2.trans_lt hmz⟩
    rw [hQ'in θ htI, hconst θ htI]

end SMInfra

-- ==== S2a

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

/-- flat–ramp–flat profile: level `A`, then slope `η`, reaching level `B` at `s` -/
noncomputable def frf (A B η s t : ℝ) : ℝ := max A (min B (B - η * (s - t)))

section FRF
variable {A B η : ℝ}

lemma frf_mono (hη : 0 ≤ η) (s : ℝ) : Monotone (frf A B η s) := by
  intro t t' h; unfold frf
  exact max_le_max le_rfl (min_le_min le_rfl (by nlinarith))

lemma clamp_lip (A B u v : ℝ) : |max A (min B u) - max A (min B v)| ≤ |u - v| := by
  rw [max_comm A, max_comm A]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

lemma frf_lip (hη : 0 ≤ η) (s : ℝ) {t t' : ℝ} (h : t ≤ t') :
    frf A B η s t' - frf A B η s t ≤ η * (t' - t) := by
  unfold frf
  refine (le_abs_self _).trans ((clamp_lip _ _ _ _).trans (le_of_eq ?_))
  rw [show (B - η * (s - t')) - (B - η * (s - t)) = η * (t' - t) by ring]
  exact abs_of_nonneg (mul_nonneg hη (by linarith))

lemma frf_ge (s t : ℝ) : A ≤ frf A B η s t := le_max_left _ _

lemma frf_le (hAB : A ≤ B) (s t : ℝ) : frf A B η s t ≤ B :=
  max_le hAB (min_le_left _ _)

lemma frf_of_ge (hAB : A ≤ B) (hη : 0 ≤ η) {s t : ℝ} (h : s ≤ t) : frf A B η s t = B := by
  unfold frf
  rw [min_eq_left (by nlinarith), max_eq_right hAB]

lemma frf_of_le (hη : 0 < η) {s t : ℝ} (h : t ≤ s - (B - A) / η) : frf A B η s t = A := by
  unfold frf
  have : B - η * (s - t) ≤ A := by
    have : (B - A) / η ≤ s - t := by linarith
    rw [div_le_iff₀ hη] at this; nlinarith
  rw [max_eq_left (le_trans (min_le_right _ _) this)]

lemma frf_ramp (hη : 0 < η) {s t : ℝ} (h1 : s - (B - A) / η ≤ t) (h2 : t ≤ s) :
    frf A B η s t = B - η * (s - t) := by
  unfold frf
  have h3 : A ≤ B - η * (s - t) := by
    have : s - t ≤ (B - A) / η := by linarith
    rw [le_div_iff₀ hη] at this; nlinarith
  rw [min_eq_right (by nlinarith), max_eq_right h3]

lemma frf_anti_s (hη : 0 ≤ η) (t : ℝ) {s s' : ℝ} (h : s ≤ s') : frf A B η s' t ≤ frf A B η s t := by
  unfold frf
  exact max_le_max le_rfl (min_le_min le_rfl (by nlinarith))

lemma frf_lip_s (hη : 0 ≤ η) (t s s' : ℝ) : |frf A B η s' t - frf A B η s t| ≤ η * |s' - s| := by
  unfold frf
  have key := clamp_lip A B
  calc _ ≤ |(B - η * (s' - t)) - (B - η * (s - t))| := key _ _
    _ = η * |s' - s| := by
        rw [show (B - η * (s' - t)) - (B - η * (s - t)) = -(η * (s' - s)) by ring, abs_neg,
          abs_mul, abs_of_nonneg hη]

lemma frf_continuous (s : ℝ) : Continuous (frf A B η s) := by unfold frf; fun_prop

end FRF

end SMInfra

-- ==== S2b

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma setIntegral_pos_of_contOn {g : ℝ → ℝ} {x y t1 : ℝ} (hx : D.lo ≤ x) (hxy : x < y)
    (hy : y ≤ D.hi) (hg : ContinuousOn g (Icc x y)) (hg0 : ∀ t ∈ Icc x y, 0 ≤ g t)
    (ht1 : t1 ∈ Icc x y) (hpos : 0 < g t1) : 0 < ∫ t in Icc x y, g t ∂D.law := by
  have hint : IntegrableOn g (Icc x y) D.law := hg.integrableOn_compact isCompact_Icc
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Icc hg0) hint]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hg t1 ht1) (g t1 / 2) (by linarith)
  set a := max x (t1 - δ / 2)
  set b := min y (t1 + δ / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    refine ⟨⟨hxy, by linarith [ht1.2]⟩, by linarith [ht1.1], by linarith⟩
  have hsub : Icc a b ⊆ Function.support g ∩ Icc x y := by
    intro t ht
    have htI : t ∈ Icc x y := ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
    refine ⟨?_, htI⟩
    have hd : dist t t1 < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t1 - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
      have h2 : t ≤ t1 + δ / 2 := ht.2.trans (min_le_right _ _)
      constructor <;> linarith
    have := hball htI hd
    rw [Real.dist_eq, abs_lt] at this
    simp only [Function.mem_support]
    linarith [this.1]
  exact lt_of_lt_of_le (law_Icc_pos (hx.trans (le_max_left _ _)) hab ((min_le_left _ _).trans hy))
    (measure_mono hsub)

lemma zero_of_zero_off_point {h : ℝ → ℝ} {x y p : ℝ} (hxy : x < y) (hc : ContinuousOn h (Icc x y))
    (h0 : ∀ t ∈ Icc x y, t ≠ p → h t = 0) : ∀ t ∈ Icc x y, h t = 0 := by
  intro t ht
  by_cases htp : t = p
  swap
  · exact h0 t ht htp
  subst htp
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hc t ht) (|h t|) (abs_pos.2 hne)
  rcases lt_or_ge t y with hty | hty
  · set t' := t + min (δ / 2) ((y - t) / 2)
    have hm : 0 < min (δ / 2) ((y - t) / 2) := lt_min (by linarith) (by linarith)
    have hm2 : min (δ / 2) ((y - t) / 2) ≤ (y - t) / 2 := min_le_right _ _
    have hm1 : min (δ / 2) ((y - t) / 2) ≤ δ / 2 := min_le_left _ _
    have ht'I : t' ∈ Icc x y := ⟨by linarith [ht.1], by linarith⟩
    have hd : dist t' t < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hball ht'I hd
    rw [h0 t' ht'I (by linarith), Real.dist_eq, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  · have htx : x < t := lt_of_lt_of_le hxy hty
    set t' := t - min (δ / 2) ((t - x) / 2)
    have hm : 0 < min (δ / 2) ((t - x) / 2) := lt_min (by linarith) (by linarith)
    have hm2 : min (δ / 2) ((t - x) / 2) ≤ (t - x) / 2 := min_le_right _ _
    have hm1 : min (δ / 2) ((t - x) / 2) ≤ δ / 2 := min_le_left _ _
    have ht'I : t' ∈ Icc x y := ⟨by linarith, by linarith [ht.2]⟩
    have hd : dist t' t < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := hball ht'I hd
    rw [h0 t' ht'I (by linarith), Real.dist_eq, zero_sub, abs_neg] at this
    exact lt_irrefl _ this

/-- **Window lemma**: an `η`-Lipschitz nondecreasing `Q` on `[x,y]` with `Q ≥ A` has a
flat–ramp–flat rearrangement `G = frf A (Q y) η s` of the same `F`-mass, which differs from `Q`
by a single crossing; hence either `G` has strictly larger first moment or `G = Q`. -/
lemma window_lemma {Q : ℝ → ℝ} {x y A η s0 : ℝ} (hη : 0 < η) (hx : D.lo ≤ x) (hxy : x < y)
    (hy : y ≤ D.hi) (hQm : MonotoneOn Q (Icc x y))
    (hQlip : ∀ t ∈ Icc x y, ∀ t' ∈ Icc x y, t ≤ t' → Q t' - Q t ≤ η * (t' - t))
    (hA : ∀ t ∈ Icc x y, A ≤ Q t) (hs0 : s0 ≤ y)
    (hs0Q : ∀ t ∈ Icc x y, Q t ≤ frf A (Q y) η s0 t) :
    ∃ s ∈ Icc s0 y, ∫ t in Icc x y, (frf A (Q y) η s t - Q t) ∂D.law = 0 ∧
      (0 < ∫ t in Icc x y, t * (frf A (Q y) η s t - Q t) ∂D.law ∨
        ∀ t ∈ Icc x y, Q t = frf A (Q y) η s t) := by
  set B := Q y with hB
  have hyI : y ∈ Icc x y := ⟨hxy.le, le_rfl⟩
  have hAB : A ≤ B := hA y hyI
  have hQc : ContinuousOn Q (Icc x y) := by
    have : LipschitzOnWith η.toNNReal Q (Icc x y) := by
      refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total t t' with h | h
      · have h1 := hQlip t ht t' ht' h
        have h2 := hQm ht ht' h
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        rw [Real.coe_toNNReal η hη.le]; linarith
      · have h1 := hQlip t' ht' t ht h
        have h2 := hQm ht' ht h
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        rw [Real.coe_toNNReal η hη.le]; linarith
    exact this.continuousOn
  have hQint : IntegrableOn Q (Icc x y) D.law := hQc.integrableOn_compact isCompact_Icc
  have hGint : ∀ s, IntegrableOn (frf A B η s) (Icc x y) D.law := fun s =>
    (frf_continuous s).continuousOn.integrableOn_compact isCompact_Icc
  set M : ℝ → ℝ := fun s => ∫ t in Icc x y, frf A B η s t ∂D.law with hMdef
  have hMc : Continuous M := by
    have : LipschitzWith η.toNNReal M := by
      refine LipschitzWith.of_dist_le_mul fun s s' => ?_
      rw [Real.dist_eq, Real.dist_eq]
      simp only [hMdef]; rw [Real.coe_toNNReal η hη.le]
      rw [← integral_sub (hGint s) (hGint s')]
      calc |∫ t in Icc x y, (frf A B η s t - frf A B η s' t) ∂D.law|
          ≤ ∫ t in Icc x y, |frf A B η s t - frf A B η s' t| ∂D.law := abs_integral_le_integral_abs
        _ ≤ ∫ t in Icc x y, η * |s - s'| ∂D.law := by
            apply setIntegral_mono_on ((hGint s).sub (hGint s')).abs (integrableOn_const (by simp))
              measurableSet_Icc
            intro t _; exact frf_lip_s hη.le t s' s
        _ = D.law.real (Icc x y) * (η * |s - s'|) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (η * |s - s'|) :=
            mul_le_mul_of_nonneg_right measureReal_le_one (mul_nonneg hη.le (abs_nonneg _))
        _ = η * |s - s'| := one_mul _
    exact this.continuous
  have hM0 : ∫ t in Icc x y, Q t ∂D.law ≤ M s0 :=
    setIntegral_mono_on hQint (hGint s0) measurableSet_Icc hs0Q
  have hMy : M y ≤ ∫ t in Icc x y, Q t ∂D.law := by
    apply setIntegral_mono_on (hGint y) hQint measurableSet_Icc
    intro t ht
    unfold frf
    apply max_le (hA t ht)
    have := hQlip t ht y hyI ht.2
    exact (min_le_right _ _).trans (by linarith)
  obtain ⟨s, hs, hMs⟩ := intermediate_value_Icc' hs0 hMc.continuousOn ⟨hMy, hM0⟩
  refine ⟨s, hs, ?_, ?_⟩
  · rw [integral_sub (hGint s) hQint]
    simp only [hMdef] at hMs
    rw [hMs, sub_self]
  set h : ℝ → ℝ := fun t => frf A B η s t - Q t with hh
  have hhc : ContinuousOn h (Icc x y) := (frf_continuous s).continuousOn.sub hQc
  -- once positive, nonnegative afterwards
  have hsc : ∀ t ∈ Icc x y, ∀ t' ∈ Icc x y, t ≤ t' → 0 < h t → 0 ≤ h t' := by
    intro t ht t' ht' htt' hpos
    simp only [hh] at hpos ⊢
    rcases le_total s t' with h1 | h1
    · rw [frf_of_ge hAB hη.le h1]
      have := hQm ht' hyI ht'.2
      linarith
    · by_cases h2 : t ≤ s - (B - A) / η
      · rw [frf_of_le hη h2] at hpos
        linarith [hA t ht]
      · push Not at h2
        rw [frf_ramp hη h2.le (htt'.trans h1)] at hpos
        rw [frf_ramp hη (h2.le.trans htt') h1]
        have := hQlip t ht t' ht' htt'
        nlinarith
  obtain ⟨p, hp⟩ : ∃ p, ∀ t ∈ Icc x y, 0 ≤ (t - p) * h t := by
    set S := {t | t ∈ Icc x y ∧ 0 < h t} with hS
    by_cases hne : S.Nonempty
    · have hbdd : BddBelow S := ⟨x, fun t ht => ht.1.1⟩
      refine ⟨sInf S, fun t ht => ?_⟩
      rcases lt_trichotomy t (sInf S) with h1 | h1 | h1
      · have : h t ≤ 0 := by
          by_contra hc; push Not at hc
          exact absurd (csInf_le hbdd ⟨ht, hc⟩) (not_le.2 h1)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) this
      · rw [h1, sub_self, zero_mul]
      · obtain ⟨t', ht', ht't⟩ := exists_lt_of_csInf_lt hne h1
        exact mul_nonneg (by linarith) (hsc t' ht'.1 t ht ht't.le ht'.2)
    · refine ⟨y, fun t ht => mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) ?_⟩
      by_contra hc; push Not at hc
      exact hne ⟨t, ht, hc⟩
  have hgc : ContinuousOn (fun t => (t - p) * h t) (Icc x y) :=
    (continuousOn_id.sub continuousOn_const).mul hhc
  have hint1 : IntegrableOn (fun t => (t - p) * h t) (Icc x y) D.law :=
    hgc.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn h (Icc x y) D.law := hhc.integrableOn_compact isCompact_Icc
  have hmom : ∫ t in Icc x y, t * h t ∂D.law = ∫ t in Icc x y, (t - p) * h t ∂D.law := by
    have h0 : ∫ t in Icc x y, h t ∂D.law = 0 := by
      simp only [hh]; rw [integral_sub (hGint s) hQint]
      simp only [hMdef] at hMs
      rw [hMs, sub_self]
    have : (fun t => t * h t) = fun t => (t - p) * h t + p * h t := by funext t; ring
    rw [this, integral_add hint1 (hint2.const_mul p), integral_const_mul, h0, mul_zero, add_zero]
  by_cases hpos : ∃ t1 ∈ Icc x y, 0 < (t1 - p) * h t1
  · obtain ⟨t1, ht1, hpos1⟩ := hpos
    left
    show 0 < ∫ t in Icc x y, t * h t ∂D.law
    rw [hmom]
    exact setIntegral_pos_of_contOn hx hxy hy hgc hp ht1 hpos1
  · right
    push Not at hpos
    have hz : ∀ t ∈ Icc x y, t ≠ p → h t = 0 := by
      intro t ht htp
      have h1 := le_antisymm (hpos t ht) (hp t ht)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd (sub_eq_zero.1 h2) htp
      · exact h2
    intro t ht
    have := zero_of_zero_off_point hxy hhc hz t ht
    simp only [hh] at this
    linarith

end SMInfra

-- ==== S2c

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-- monotone `η`-Lipschitz on `Θ` -/
def MonoLip (D : ValueDist) (η : ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ θ ∈ Icc D.lo D.hi, ∀ θ' ∈ Icc D.lo D.hi, θ ≤ θ' → 0 ≤ L θ' - L θ ∧ L θ' - L θ ≤ η * (θ' - θ)

lemma monoLip_integrable {η : ℝ} {L : ℝ → ℝ} (hL : MonoLip D η L) : Integrable L D.law :=
  U_integrable (Q := L) (η := η) ⟨hL, fun _ _ => le_rfl, fun _ _ h => absurd h (lt_irrefl _)⟩

/-- a pair `(Q', L)` with `Q'` feasible and `L ≤ Q'` monotone `η`-Lipschitz cannot beat an optimum -/
lemma improve2 {η α : ℝ} {n k : ℕ} (hη : 0 < η) (hα : α ∈ Ioo (0:ℝ) 1) {Q U Q' L : ℝ → ℝ}
    (hopt : IsOptimal D η α n k Q U)
    (hQ'r : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q' θ ∧ Q' θ ≤ 1) (hQ'm : MonotoneOn Q' (Icc D.lo D.hi))
    (hQ'c : CIF D n k Q') (hL : MonoLip D η L) (hLQ : ∀ θ ∈ Icc D.lo D.hi, L θ ≤ Q' θ)
    (hgain : obj D α Q U < obj D α Q' L) : False := by
  obtain ⟨-, hmax⟩ := hopt
  have hQ'0 : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q' θ := fun θ hθ => (hQ'r θ hθ).1
  have hIC' := ubar_IC hη hQ'0 hQ'm
  have hle := hmax Q' (Ubar D η Q') ⟨hQ'r, hQ'm, hQ'c, hIC'⟩
  have hLle : ∀ θ ∈ Icc D.lo D.hi, L θ ≤ Ubar D η Q' θ := fun θ hθ =>
    le_ubar hθ.1 (fun t ht => by
      have htI : t ∈ Icc D.lo D.hi := ⟨ht.1, ht.2.trans hθ.2⟩
      have h1 := (hL t htI θ hθ ht.2).2
      have h3 := hLQ t htI
      linarith)
  have : obj D α Q' L ≤ obj D α Q' (Ubar D η Q') := by
    unfold obj
    have hA' := (thetaQ_integrable hQ'm hQ'r).const_mul α
    apply integral_mono_ae
    · exact (hA'.add ((monoLip_integrable hL).const_mul (1 - α))).congr
        (ae_of_all _ fun θ => by simp only [Pi.add_apply]; ring)
    · exact (hA'.add ((U_integrable hIC').const_mul (1 - α))).congr
        (ae_of_all _ fun θ => by simp only [Pi.add_apply]; ring)
    · filter_upwards [ae_mem D] with θ hθ
      have := mul_le_mul_of_nonneg_left (hLle θ hθ) (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
      linarith
  linarith

/-- **Window perturbation**: on a window `[x,y]` replace `Q` by `(1 - σ) Q + σ G` (and `U`
likewise) for a monotone `η`-Lipschitz `G` with the same mass and larger first moment. -/
lemma window_perturb {η α : ℝ} {n k : ℕ} (hη : 0 < η) (hα : α ∈ Ioo (0:ℝ) 1) {Q U G : ℝ → ℝ}
    (hopt : IsOptimal D η α n k Q U) {x y σ : ℝ} (hx : D.lo ≤ x) (hxy : x < y) (hy : y ≤ D.hi)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hGm : MonotoneOn G (Icc x y))
    (hGlip : ∀ t ∈ Icc x y, ∀ t' ∈ Icc x y, t ≤ t' → G t' - G t ≤ η * (t' - t))
    (hGc : ContinuousOn G (Icc x y))
    (hG0 : ∀ t ∈ Icc x y, 0 ≤ G t) (hGle : ∀ t ∈ Icc x y, G t ≤ Q y)
    (hGy : G y = Q y) (hUy : U y = Q y)
    (hGx : x = D.lo ∨ (G x = Q x ∧ U x = Q x))
    (hmass : ∫ t in Icc x y, (G t - Q t) ∂D.law = 0)
    (hmom : 0 < ∫ t in Icc x y, t * (G t - Q t) ∂D.law)
    (hcif : ∀ θ ∈ Icc x y, σ * D.law.real (Ico x θ) ≤ Slk D n k Q θ) : False := by
  obtain ⟨⟨hQr, hQm, hcifQ, hIC⟩, -⟩ := id hopt
  have hQi := Q_integrable hQm hQr
  have hyI : y ∈ Icc D.lo D.hi := ⟨hx.trans hxy.le, hy⟩
  have hxI : x ∈ Icc D.lo D.hi := ⟨hx, hxy.le.trans hy⟩
  have hsub : ∀ t ∈ Icc x y, t ∈ Icc D.lo D.hi := fun t ht => ⟨hx.trans ht.1, ht.2.trans hy⟩
  have hQy1 := (hQr y hyI).2
  set Q' : ℝ → ℝ := fun t => if t ∈ Icc x y then (1 - σ) * Q t + σ * G t else Q t with hQ'
  set L : ℝ → ℝ := fun t => if t ∈ Icc x y then (1 - σ) * U t + σ * G t else U t with hLd
  have hQ'r : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Q' θ ∧ Q' θ ≤ 1 := by
    intro θ hθ
    simp only [hQ']
    split_ifs with h
    · have := hQr θ hθ; have := hG0 θ h; have := hGle θ h
      constructor <;> nlinarith
    · exact hQr θ hθ
  have hQ'm : MonotoneOn Q' (Icc D.lo D.hi) := by
    intro t ht t' ht' htt'
    have hq := hQm ht ht' htt'
    simp only [hQ']
    split_ifs with h1 h2 h2
    · have := hGm h1 h2 htt'; nlinarith
    · have h3 : y < t' := by
        by_contra hc; push Not at hc; exact h2 ⟨h1.1.trans htt', hc⟩
      have := hQm hyI ht' h3.le
      have := hQm (hsub t h1) hyI h1.2
      have := hGle t h1
      nlinarith
    · have h3 : t < x := by
        by_contra hc; push Not at hc; exact h1 ⟨hc, htt'.trans h2.2⟩
      rcases hGx with hx0 | ⟨hGx, -⟩
      · exact absurd (hx0 ▸ h3) (not_lt.2 ht.1)
      · have h4 := hQm ht hxI h3.le
        have h5 := hQm hxI ht' h2.1
        have h6 := hGm ⟨le_rfl, hxy.le⟩ h2 h2.1
        nlinarith
    · exact hq
  have hQ'diff : ∀ t, Q' t - Q t = (Icc x y).indicator (fun t => σ * (G t - Q t)) t := by
    intro t; simp only [hQ', indicator]; split_ifs <;> ring
  have hGQi : IntegrableOn (fun t => G t - Q t) (Icc x y) D.law :=
    (hGc.integrableOn_compact isCompact_Icc).sub hQi.integrableOn
  have hQ'i : Integrable Q' D.law := Q_integrable hQ'm hQ'r
  have hcif' : CIF D n k Q' := by
    apply cif_of_le hQi hQ'i
    intro θ hθ
    simp_rw [hQ'diff]
    rw [setIntegral_indicator measurableSet_Icc]
    by_cases h1 : θ ≤ x
    · have : Icc θ D.hi ∩ Icc x y = Icc x y := by
        ext t; simp only [mem_inter_iff, mem_Icc]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro ⟨h3, h4⟩; exact ⟨⟨h1.trans h3, h4.trans hy⟩, h3, h4⟩
      rw [this, integral_const_mul, hmass, mul_zero]
      have := hcifQ θ hθ; unfold Slk; linarith
    push Not at h1
    by_cases h2 : y < θ
    · have : Icc θ D.hi ∩ Icc x y = ∅ := by
        ext t; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h3, -⟩, -, h4⟩; linarith
      rw [this, Measure.restrict_empty, integral_zero_measure]
      have := hcifQ θ hθ; unfold Slk; linarith
    push Not at h2
    have hI : Icc θ D.hi ∩ Icc x y = Icc θ y := by
      ext t; simp only [mem_inter_iff, mem_Icc]
      constructor
      · rintro ⟨⟨h3, -⟩, -, h4⟩; exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4.trans hy⟩, h1.le.trans h3, h4⟩
    rw [hI]
    have hU : Icc x y = Ico x θ ∪ Icc θ y := (Ico_union_Icc_eq_Icc h1.le h2).symm
    have hsplit := hmass
    rw [hU, setIntegral_union (Set.disjoint_left.2 fun t ht ht' => absurd ht'.1 (not_le.2 ht.2))
      measurableSet_Icc (hGQi.mono_set (hU ▸ subset_union_left))
      (hGQi.mono_set (hU ▸ subset_union_right))] at hsplit
    rw [integral_const_mul]
    have hb : -∫ t in Ico x θ, (G t - Q t) ∂D.law ≤ D.law.real (Ico x θ) := by
      rw [← integral_neg]
      calc ∫ t in Ico x θ, -(G t - Q t) ∂D.law ≤ ∫ t in Ico x θ, (1:ℝ) ∂D.law := by
            apply setIntegral_mono_on (hGQi.mono_set (hU ▸ subset_union_left)).neg
              (integrableOn_const (by simp)) measurableSet_Ico
            intro t ht
            have htI : t ∈ Icc x y := ⟨ht.1, ht.2.le.trans h2⟩
            have := hG0 t htI; have := (hQr t (hsub t htI)).2
            show -(G t - Q t) ≤ 1
            linarith
        _ = D.law.real (Ico x θ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have := hcif θ ⟨h1.le, h2⟩
    nlinarith
  -- the utility
  have hL : MonoLip D η L := by
    have hin : ∀ t ∈ Icc x y, ∀ t' ∈ Icc x y, t ≤ t' →
        0 ≤ L t' - L t ∧ L t' - L t ≤ η * (t' - t) := by
      intro t ht t' ht' htt'
      simp only [hLd, if_pos ht, if_pos ht']
      have h1 := hIC.1 t (hsub t ht) t' (hsub t' ht') htt'
      have h2 := hGm ht ht' htt'
      have h3 := hGlip t ht t' ht' htt'
      constructor <;> nlinarith
    have hLy : L y = U y := by
      have hm : y ∈ Icc x y := ⟨hxy.le, le_rfl⟩
      simp only [hLd, hm, if_true]; rw [hGy, hUy]; ring
    have hout : ∀ t, t ∉ Icc x y → L t = U t := fun t h => by simp only [hLd, if_neg h]
    intro t ht t' ht' htt'
    by_cases h1 : t ∈ Icc x y <;> by_cases h2 : t' ∈ Icc x y
    · exact hin t h1 t' h2 htt'
    · have h3 : y < t' := by
        by_contra hc; push Not at hc; exact h2 ⟨h1.1.trans htt', hc⟩
      have a1 := hin t h1 y ⟨hxy.le, le_rfl⟩ h1.2
      have a2 := hIC.1 y hyI t' ht' h3.le
      rw [hout t' h2]; rw [hLy] at a1
      constructor <;> nlinarith
    · have h3 : t < x := by
        by_contra hc; push Not at hc; exact h1 ⟨hc, htt'.trans h2.2⟩
      rcases hGx with hx0 | ⟨hGx, hUx⟩
      · exact absurd (hx0 ▸ h3) (not_lt.2 ht.1)
      have hLx : L x = U x := by
        have hm : x ∈ Icc x y := ⟨le_rfl, hxy.le⟩
        simp only [hLd, hm, if_true]; rw [hGx, hUx]; ring
      have a1 := hin x ⟨le_rfl, hxy.le⟩ t' h2 h2.1
      have a2 := hIC.1 t ht x hxI h3.le
      rw [hout t h1]; rw [hLx] at a1
      constructor <;> nlinarith
    · rw [hout t h1, hout t' h2]; exact hIC.1 t ht t' ht' htt'
  have hLQ : ∀ θ ∈ Icc D.lo D.hi, L θ ≤ Q' θ := by
    intro θ hθ
    have := hIC.2.1 θ hθ
    simp only [hLd, hQ']
    split_ifs
    · nlinarith [hσ1]
    · exact this
  refine improve2 hη hα hopt hQ'r hQ'm hcif' hL hLQ ?_
  -- the gain
  have hUi := U_integrable hIC
  have hLi := monoLip_integrable hL
  have hA := (thetaQ_integrable hQm hQr).const_mul α
  have hA' := (thetaQ_integrable hQ'm hQ'r).const_mul α
  have h0 : Integrable (fun θ => α * θ * Q θ + (1 - α) * U θ) D.law :=
    (hA.add (hUi.const_mul (1 - α))).congr (ae_of_all _ fun θ => by simp only [Pi.add_apply]; ring)
  have h1 : Integrable (fun θ => α * θ * Q' θ + (1 - α) * L θ) D.law :=
    (hA'.add (hLi.const_mul (1 - α))).congr (ae_of_all _ fun θ => by simp only [Pi.add_apply]; ring)
  have hmomi : IntegrableOn (fun t => t * (G t - Q t)) (Icc x y) D.law :=
    Integrable.of_integral_ne_zero hmom.ne'
  have hGUi : IntegrableOn (fun t => G t - U t) (Icc x y) D.law :=
    (hGc.integrableOn_compact isCompact_Icc).sub hUi.integrableOn
  have hdiff : obj D α Q' L - obj D α Q U =
      ∫ θ in Icc x y, σ * (α * (θ * (G θ - Q θ)) + (1 - α) * (G θ - U θ)) ∂D.law := by
    unfold obj
    rw [← integral_sub h1 h0, ← integral_indicator measurableSet_Icc]
    congr 1; funext θ
    simp only [hQ', hLd, indicator]
    split_ifs <;> ring
  have hge : ∫ θ in Icc x y, σ * (α * (θ * (G θ - Q θ)) + (1 - α) * (G θ - Q θ)) ∂D.law ≤
      ∫ θ in Icc x y, σ * (α * (θ * (G θ - Q θ)) + (1 - α) * (G θ - U θ)) ∂D.law := by
    apply setIntegral_mono_on (((hmomi.const_mul α).add (hGQi.const_mul (1 - α))).const_mul σ)
      (((hmomi.const_mul α).add (hGUi.const_mul (1 - α))).const_mul σ) measurableSet_Icc
    intro t ht
    have := hIC.2.1 t (hsub t ht)
    have : (1 - α) * (G t - Q t) ≤ (1 - α) * (G t - U t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [hα.2])
    exact mul_le_mul_of_nonneg_left (by simp only [Pi.add_apply]; linarith) hσ.le
  have hval : ∫ θ in Icc x y, σ * (α * (θ * (G θ - Q θ)) + (1 - α) * (G θ - Q θ)) ∂D.law =
      σ * (α * ∫ θ in Icc x y, θ * (G θ - Q θ) ∂D.law) := by
    rw [integral_const_mul, integral_add (hmomi.const_mul α) (hGQi.const_mul (1 - α)),
      integral_const_mul, integral_const_mul, hmass, mul_zero, add_zero]
  have : 0 < σ * (α * ∫ θ in Icc x y, θ * (G θ - Q θ) ∂D.law) :=
    mul_pos hσ (mul_pos hα.1 hmom)
  linarith

end SMInfra

-- ==== S2d

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma law_singleton (d : ℝ) : D.law {d} = 0 := by
  rw [law_apply D (measurableSet_singleton d)]
  exact setLIntegral_measure_zero _ _
    (measure_mono_null inter_subset_left (Real.volume_singleton))

lemma integral_Icc_eq_sub {g : ℝ → ℝ} (hg : Integrable g D.law) {θ : ℝ} (hθ : θ ∈ Icc D.lo D.hi) :
    ∫ t in Icc θ D.hi, g t ∂D.law = ∫ t, g t ∂D.law - ∫ t in Ico D.lo θ, g t ∂D.law := by
  rw [integral_eq_Icc D g]
  have hU : Icc D.lo D.hi = Ico D.lo θ ∪ Icc θ D.hi := (Ico_union_Icc_eq_Icc hθ.1 hθ.2).symm
  rw [hU, setIntegral_union (Set.disjoint_left.2 fun t ht ht' => absurd ht'.1 (not_le.2 ht.2))
    measurableSet_Icc hg.integrableOn hg.integrableOn]
  ring

/-- the squeezed allocation -/
noncomputable def sqQ (Q : ℝ → ℝ) (v d h ℓ η t : ℝ) : ℝ :=
  if t < d - h then min (Q t) (v - ℓ) else if t ≤ d then v - ℓ + η * (t - (d - h)) else Q t

/-- the squeezed utility -/
noncomputable def sqL (U : ℝ → ℝ) (v d h ℓ η t : ℝ) : ℝ :=
  if t < d - h then min (U t) (v - ℓ) else if t ≤ d then v - ℓ + η * (t - (d - h))
  else max (U t) (v - ℓ + η * h)


section Squeeze
variable {η α : ℝ} {n k : ℕ} {Q U : ℝ → ℝ} {a d v h ℓ : ℝ}

/-- pointwise shape of `sqQ - Q` (off the point `d`) -/
lemma sqQ_sub {t : ℝ} (hflat : ∀ t ∈ Ico a d, Q t = v) (hah : a ≤ d - h) (htd : t ≠ d) :
    sqQ Q v d h ℓ η t - Q t =
      if t < d - h then min (Q t) (v - ℓ) - Q t else if t < d then η * (t - (d - h)) - ℓ else 0 := by
  unfold sqQ
  split_ifs with h1 h2 h3 h3
  · rfl
  · rw [hflat t ⟨hah.trans (not_lt.1 h1), h3⟩]; ring
  · exact absurd (lt_of_le_of_ne h2 htd) h3
  · exact absurd (h3.le) h2
  · ring

lemma sqQ_mono (hη : 0 ≤ η) (hQm : MonotoneOn Q (Icc D.lo D.hi)) (hh : 0 ≤ h)
    (hjump : ∀ t ∈ Ioc d D.hi, v - ℓ + η * h ≤ Q t) :
    MonotoneOn (sqQ Q v d h ℓ η) (Icc D.lo D.hi) := by
  intro t ht t' ht' htt'
  unfold sqQ
  split_ifs <;> first
    | exact min_le_min (hQm ht ht' htt') le_rfl
    | exact hQm ht ht' htt'
    | (exfalso; linarith)
    | (have hm := min_le_right (Q t) (v - ℓ); nlinarith)
    | (have hm := min_le_right (Q t) (v - ℓ); have hj := hjump t' ⟨by linarith, ht'.2⟩; nlinarith)
    | (have hj := hjump t' ⟨by linarith, ht'.2⟩; nlinarith)

lemma sqL_monoLip (hη : 0 ≤ η) (hU : MonoLip D η U) (hh : 0 ≤ h) (hdh : D.lo ≤ d - h)
    (hd : d ≤ D.hi) (hUdh : v - ℓ ≤ U (d - h)) (hUd : U d ≤ v - ℓ + η * h) :
    MonoLip D η (sqL U v d h ℓ η) := by
  have hdhI : d - h ∈ Icc D.lo D.hi := ⟨hdh, by linarith⟩
  have hdI : d ∈ Icc D.lo D.hi := ⟨by linarith, hd⟩
  have hA : ∀ t ∈ Icc D.lo D.hi, t < d - h →
      0 ≤ (v - ℓ) - min (U t) (v - ℓ) ∧ (v - ℓ) - min (U t) (v - ℓ) ≤ η * (d - h - t) := by
    intro t ht h1
    have := hU t ht (d - h) hdhI h1.le
    constructor
    · linarith [min_le_right (U t) (v - ℓ)]
    · rcases le_total (U t) (v - ℓ) with h2 | h2
      · rw [min_eq_left h2]; linarith
      · rw [min_eq_right h2]; nlinarith
  have hB : ∀ t ∈ Icc D.lo D.hi, d < t →
      0 ≤ max (U t) (v - ℓ + η * h) - (v - ℓ + η * h) ∧
        max (U t) (v - ℓ + η * h) - (v - ℓ + η * h) ≤ η * (t - d) := by
    intro t ht h1
    have := hU d hdI t ht h1.le
    constructor
    · linarith [le_max_right (U t) (v - ℓ + η * h)]
    · rcases le_total (U t) (v - ℓ + η * h) with h2 | h2
      · rw [max_eq_right h2]; nlinarith
      · rw [max_eq_left h2]; linarith
  intro t ht t' ht' htt'
  have hUt := hU t ht t' ht' htt'
  have hmin : 0 ≤ min (U t') (v - ℓ) - min (U t) (v - ℓ) ∧
      min (U t') (v - ℓ) - min (U t) (v - ℓ) ≤ η * (t' - t) := by
    constructor
    · linarith [min_le_min (show U t ≤ U t' by linarith [hUt.1]) (le_refl (v - ℓ))]
    · rcases le_total (U t') (v - ℓ) with h2 | h2
      · rw [min_eq_left h2, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h2]; linarith [min_le_right (U t) (v - ℓ), min_le_left (U t) (v - ℓ),
          show (v - ℓ) - min (U t) (v - ℓ) ≤ U t' - U t by
            rcases le_total (U t) (v - ℓ) with h3 | h3
            · rw [min_eq_left h3]; linarith
            · rw [min_eq_right h3]; linarith]
  have hmax : 0 ≤ max (U t') (v - ℓ + η * h) - max (U t) (v - ℓ + η * h) ∧
      max (U t') (v - ℓ + η * h) - max (U t) (v - ℓ + η * h) ≤ η * (t' - t) := by
    constructor
    · linarith [max_le_max (show U t ≤ U t' by linarith [hUt.1]) (le_refl (v - ℓ + η * h))]
    · rcases le_total (U t) (v - ℓ + η * h) with h2 | h2
      · rw [max_eq_right h2]
        rcases le_total (U t') (v - ℓ + η * h) with h3 | h3
        · rw [max_eq_right h3]; nlinarith
        · rw [max_eq_left h3]; linarith
      · rw [max_eq_left h2, max_eq_left (by linarith)]; linarith
  unfold sqL
  split_ifs <;> first
    | exact hmin
    | exact hmax
    | (exfalso; linarith)
    | (constructor <;> nlinarith)
    | (have e1 := hA t ht (by linarith); constructor <;> nlinarith)
    | (have e2 := hB t' ht' (by linarith); constructor <;> nlinarith)
    | (have e1 := hA t ht (by linarith); have e2 := hB t' ht' (by linarith); constructor <;> nlinarith)

lemma sqQ_lip_l (t ℓ ℓ' : ℝ) : |sqQ Q v d h ℓ η t - sqQ Q v d h ℓ' η t| ≤ |ℓ - ℓ'| := by
  unfold sqQ
  split_ifs
  · refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    rw [max_eq_right (abs_nonneg _), show v - ℓ - (v - ℓ') = -(ℓ - ℓ') by ring, abs_neg]
  · rw [show v - ℓ + η * (t - (d - h)) - (v - ℓ' + η * (t - (d - h))) = -(ℓ - ℓ') by ring, abs_neg]
  · simp

set_option maxHeartbeats 1000000 in
lemma squeeze (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (hα : α ∈ Ioo (0:ℝ) 1)
    (hopt : IsOptimal D η α n k Q U) {x0 ℓ0 : ℝ} (hx0 : D.lo ≤ x0) (hx0a : x0 < a) (had : a < d)
    (hd : d ≤ D.hi) (hflat : ∀ t ∈ Ico a d, Q t = v) (hUQ : ∀ t ∈ Ico a d, U t = Q t)
    (hv : 0 < v) (hEv : v < QE D n k d) (hjump : ∀ t ∈ Ioc d D.hi, QE D n k d ≤ Q t)
    (hd0 : Slk D n k Q d = 0) (hpos : ∀ t ∈ Ico x0 d, 0 < Slk D n k Q t) (hℓ0 : 0 < ℓ0)
    (hleft : ∀ ℓ ∈ Ioc 0 ℓ0, ∀ θ ∈ Icc D.lo x0,
      ∫ t in Ico D.lo θ, (Q t - min (Q t) (v - ℓ)) ∂D.law ≤ Slk D n k Q θ) : False := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id hopt
  have hQi := Q_integrable hQm hQr
  have hU : MonoLip D η U := hIC.1
  have hEi : Integrable (QE D n k) D.law := integrable_of_contOn (QE_continuous n k).continuousOn
  have hE1 : QE D n k d ≤ 1 := QE_le_one' hk hkn d
  have hdI : d ∈ Icc D.lo D.hi := ⟨by linarith, hd⟩
  -- `U d ≤ v`
  have hUd : U d ≤ v := by
    by_contra hc; push Not at hc
    set h' := min (d - a) ((U d - v) / (2 * η)) with hh'
    have h'0 : 0 < h' := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have h'1 : h' ≤ d - a := min_le_left _ _
    have h'2 : h' ≤ (U d - v) / (2 * η) := min_le_right _ _
    have hmem : d - h' ∈ Ico a d := ⟨by linarith, by linarith⟩
    have h1 := (hU (d - h') ⟨by linarith, by linarith⟩ d hdI (by linarith)).2
    rw [hUQ _ hmem, hflat _ hmem] at h1
    rw [le_div_iff₀ (by linarith)] at h'2
    nlinarith
  -- continuity of `Q_E` at `d`
  have hev : ∀ᶠ t in 𝓝 d, (v + QE D n k d) / 2 < QE D n k t :=
    (QE_continuous (D := D) n k).continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ := min (r / 2) (d - a) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρa : a ≤ d - ρ := by have := min_le_right (r / 2) (d - a); linarith
  have hρr : ρ ≤ r / 2 := min_le_left _ _
  obtain ⟨y, hy, hymin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : x0 ≤ d - ρ))
    (Slk_continuous (n := n) (k := k) hQi).continuousOn
  have hδ0 : 0 < Slk D n k Q y := hpos y ⟨hy.1, by linarith [hy.2]⟩
  set ε := min (Slk D n k Q y) (min ℓ0 (min v ((QE D n k d - v) / 2))) with hεdef
  have hε0 : 0 < ε := lt_min hδ0 (lt_min hℓ0 (lt_min hv (by linarith)))
  have hεδ : ε ≤ Slk D n k Q y := min_le_left _ _
  have hεℓ : ε ≤ ℓ0 := (min_le_right _ _).trans (min_le_left _ _)
  have hεv : ε ≤ v := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεE : ε ≤ (QE D n k d - v) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set h := min ρ (ε / η) with hhdef
  have hh0 : 0 < h := lt_min hρ0 (div_pos hε0 hη)
  have hhρ : h ≤ ρ := min_le_left _ _
  have hηh : η * h ≤ ε := by
    have := min_le_right ρ (ε / η); rw [le_div_iff₀ hη] at this; linarith
  have hah : a ≤ d - h := by linarith
  have hdhI : d - h ∈ Ico a d := ⟨hah, by linarith⟩
  have hQge : ∀ t ∈ Icc D.lo D.hi, d - h ≤ t → v ≤ Q t := fun t ht h1 => by
    have := hQm ⟨by linarith, by linarith⟩ ht h1
    rwa [hflat _ hdhI] at this
  have hQle : ∀ t ∈ Icc D.lo D.hi, t < d → Q t ≤ v := fun t ht h1 => by
    rcases lt_or_ge t a with h2 | h2
    · have := hQm ht ⟨by linarith, by linarith⟩ h2.le
      rwa [hflat a ⟨le_rfl, had⟩] at this
    · exact (hflat t ⟨h2, h1⟩).le
  -- feasibility facts for `ℓ ∈ [0, η h]`
  have hrange : ∀ ℓ ∈ Icc 0 (η * h), ∀ t ∈ Icc D.lo D.hi,
      0 ≤ sqQ Q v d h ℓ η t ∧ sqQ Q v d h ℓ η t ≤ 1 := by
    intro ℓ hℓ t ht
    have hq := hQr t ht
    unfold sqQ
    split_ifs with h1 h2
    · exact ⟨le_min hq.1 (by linarith [hℓ.2]), (min_le_left _ _).trans hq.2⟩
    · constructor <;> nlinarith [hℓ.1, hℓ.2]
    · exact hq
  have hjump' : ∀ ℓ ∈ Icc 0 (η * h), ∀ t ∈ Ioc d D.hi, v - ℓ + η * h ≤ Q t := by
    intro ℓ hℓ t ht
    have := hjump t ht; linarith [hℓ.1]
  have hmono : ∀ ℓ ∈ Icc 0 (η * h), MonotoneOn (sqQ Q v d h ℓ η) (Icc D.lo D.hi) :=
    fun ℓ hℓ => sqQ_mono hη.le hQm hh0.le (hjump' ℓ hℓ)
  have hint : ∀ ℓ ∈ Icc 0 (η * h), Integrable (sqQ Q v d h ℓ η) D.law :=
    fun ℓ hℓ => Q_integrable (hmono ℓ hℓ) (hrange ℓ hℓ)
  set φ : ℝ → ℝ := fun ℓ => ∫ t, (sqQ Q v d h ℓ η t - Q t) ∂D.law with hφ
  have hφc : ContinuousOn φ (Icc 0 (η * h)) := by
    have : LipschitzOnWith 1 φ (Icc 0 (η * h)) := by
      refine LipschitzOnWith.of_dist_le_mul fun ℓ hℓ ℓ' hℓ' => ?_
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      simp only [hφ]
      have hi1 : Integrable (fun t => sqQ Q v d h ℓ η t - Q t) D.law := (hint ℓ hℓ).sub hQi
      have hi2 : Integrable (fun t => sqQ Q v d h ℓ' η t - Q t) D.law := (hint ℓ' hℓ').sub hQi
      rw [← integral_sub hi1 hi2]
      calc |∫ t, (sqQ Q v d h ℓ η t - Q t - (sqQ Q v d h ℓ' η t - Q t)) ∂D.law|
          ≤ ∫ t, |sqQ Q v d h ℓ η t - Q t - (sqQ Q v d h ℓ' η t - Q t)| ∂D.law :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t, |ℓ - ℓ'| ∂D.law := by
            apply integral_mono (hi1.sub hi2).abs
              (integrable_const _)
            intro t
            show |sqQ Q v d h ℓ η t - Q t - (sqQ Q v d h ℓ' η t - Q t)| ≤ |ℓ - ℓ'|
            rw [show sqQ Q v d h ℓ η t - Q t - (sqQ Q v d h ℓ' η t - Q t) =
              sqQ Q v d h ℓ η t - sqQ Q v d h ℓ' η t by ring]
            exact sqQ_lip_l t ℓ ℓ'
        _ = |ℓ - ℓ'| := by simp
    exact this.continuousOn
  have hφ0 : 0 < φ 0 := by
    have heq : (fun t => sqQ Q v d h 0 η t - Q t) =ᵐ[D.law]
        (Icc (d - h) d).indicator (fun t => η * (t - (d - h))) := by
      filter_upwards [ae_mem D, ae_ne d] with t ht htd
      rw [sqQ_sub hflat hah htd]
      rcases lt_or_ge t (d - h) with h1 | h1
      · rw [indicator_of_notMem (fun hm => by linarith [hm.1]), if_pos h1, sub_zero,
          min_eq_left (hQle t ht (by linarith)), sub_self]
      · rcases lt_or_gt_of_ne htd with h2 | h2
        · rw [indicator_of_mem (show t ∈ Icc (d - h) d from ⟨h1, h2.le⟩), if_neg (not_lt.2 h1), if_pos h2, sub_zero]
        · rw [indicator_of_notMem (fun hm => by linarith [hm.2]), if_neg (not_lt.2 h1),
            if_neg (not_lt.2 h2.le)]
    simp only [hφ]
    rw [integral_congr_ae heq, integral_indicator measurableSet_Icc]
    exact setIntegral_pos_of_contOn (by linarith) (by linarith) hd (by fun_prop)
      (fun t ht => mul_nonneg hη.le (by linarith [ht.1])) ⟨by linarith, le_rfl⟩
      (mul_pos hη (by linarith))
  have hφ1 : φ (η * h) < 0 := by
    have hle : ∀ᵐ t ∂D.law, sqQ Q v d h (η * h) η t - Q t ≤
        (Icc (d - h) d).indicator (fun t => -(η * (d - t))) t := by
      filter_upwards [ae_mem D, ae_ne d] with t ht htd
      rw [sqQ_sub hflat hah htd]
      rcases lt_or_ge t (d - h) with h1 | h1
      · rw [indicator_of_notMem (fun hm => by linarith [hm.1]), if_pos h1]
        linarith [min_le_left (Q t) (v - η * h)]
      · rcases lt_or_gt_of_ne htd with h2 | h2
        · rw [indicator_of_mem (show t ∈ Icc (d - h) d from ⟨h1, h2.le⟩), if_neg (not_lt.2 h1), if_pos h2]; linarith
        · rw [indicator_of_notMem (fun hm => by linarith [hm.2]), if_neg (not_lt.2 h1),
            if_neg (not_lt.2 h2.le)]
    have h2 : φ (η * h) ≤ ∫ t, (Icc (d - h) d).indicator (fun t => -(η * (d - t))) t ∂D.law :=
      integral_mono_ae ((hint _ ⟨by positivity, le_rfl⟩).sub hQi)
        ((integrable_of_contOn (by fun_prop : Continuous fun t : ℝ => -(η * (d - t))).continuousOn).indicator
          measurableSet_Icc) hle
    rw [integral_indicator measurableSet_Icc, integral_neg] at h2
    have h3 : 0 < ∫ t in Icc (d - h) d, η * (d - t) ∂D.law :=
      setIntegral_pos_of_contOn (by linarith) (by linarith) hd (by fun_prop)
        (fun t ht => mul_nonneg hη.le (by linarith [ht.2])) ⟨le_rfl, by linarith⟩
        (mul_pos hη (by linarith))
    linarith
  obtain ⟨ℓ, hℓ, hφℓ⟩ := intermediate_value_Icc' (by positivity : (0:ℝ) ≤ η * h) hφc ⟨hφ1.le, hφ0.le⟩
  have hℓ0' : 0 < ℓ := lt_of_le_of_ne hℓ.1 (fun h => by rw [← h] at hφℓ; linarith)
  have hℓ1 : ℓ < η * h := lt_of_le_of_ne hℓ.2 (fun h => by rw [h] at hφℓ; linarith)
  set Q' := sqQ Q v d h ℓ η with hQ'
  set L := sqL U v d h ℓ η with hL'
  have hQ'r := hrange ℓ hℓ
  have hQ'm := hmono ℓ hℓ
  have hQ'i := hint ℓ hℓ
  have hlo_dh : D.lo ≤ d - h := by linarith
  have hUdh : U (d - h) = v := by rw [hUQ _ hdhI, hflat _ hdhI]
  have hLml : MonoLip D η L :=
    sqL_monoLip hη.le hU hh0.le hlo_dh hd (by rw [hUdh]; linarith) (by linarith)
  have hLQ : ∀ t ∈ Icc D.lo D.hi, L t ≤ Q' t := by
    intro t ht
    have hut := hIC.2.1 t ht
    simp only [hL', hQ', sqL, sqQ]
    split_ifs with h1 h2
    · exact min_le_min hut le_rfl
    · exact le_rfl
    · have := hjump t ⟨not_le.1 h2, ht.2⟩
      exact max_le hut (by linarith)
  have hdiff_le : ∀ t ∈ Icc D.lo D.hi, Q' t - Q t ≤ η * h := by
    intro t ht
    simp only [hQ', sqQ]
    split_ifs with h1 h2
    · linarith [min_le_left (Q t) (v - ℓ)]
    · have := hQge t ht (not_lt.1 h1); nlinarith
    · linarith [mul_pos hη hh0]
  have hzero : ∀ t, d < t → Q' t - Q t = 0 := by
    intro t ht
    simp only [hQ', sqQ, if_neg (show ¬ t < d - h by linarith), if_neg (not_le.2 ht), sub_self]
  -- feasibility
  have hcif' : CIF D n k Q' := by
    apply cif_of_le hQi hQ'i
    intro θ hθ
    by_cases hz1 : θ ≤ x0
    · rw [integral_Icc_eq_sub (g := fun t => Q' t - Q t) (hQ'i.sub hQi) hθ]
      have hm : ∫ t, (Q' t - Q t) ∂D.law = 0 := hφℓ
      rw [hm, zero_sub, ← integral_neg]
      have := hleft ℓ ⟨hℓ0', by linarith⟩ θ ⟨hθ.1, hz1⟩
      refine le_of_eq_of_le ?_ this
      apply setIntegral_congr_fun measurableSet_Ico
      intro t ht
      simp only [hQ', sqQ, if_pos (show t < d - h by linarith [ht.2])]
      ring
    push Not at hz1
    by_cases hz2 : θ ≤ d - ρ
    · calc ∫ t in Icc θ D.hi, (Q' t - Q t) ∂D.law ≤ ∫ t in Icc θ D.hi, η * h ∂D.law :=
            setIntegral_mono_on (hQ'i.sub hQi).integrableOn (integrableOn_const (by simp))
              measurableSet_Icc (fun t ht => hdiff_le t ⟨hθ.1.trans ht.1, ht.2⟩)
        _ = D.law.real (Icc θ D.hi) * (η * h) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (η * h) := mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
        _ ≤ Slk D n k Q θ := by
            have hm : Slk D n k Q y ≤ Slk D n k Q θ := hymin (show θ ∈ Icc x0 (d - ρ) from ⟨hz1.le, hz2⟩)
            rw [one_mul]; linarith
    push Not at hz2
    by_cases hz3 : d < θ
    · rw [setIntegral_eq_zero_of_forall_eq_zero (fun t ht => hzero t (hz3.trans_le ht.1))]
      exact Slk_nonneg hk hkn hQr hQm hcif hθ
    push Not at hz3
    rw [int_split (g := fun t => Q' t - Q t) (hQ'i.sub hQi) hz3 hd]
    have h2 : ∫ t in Icc d D.hi, (Q' t - Q t) ∂D.law = 0 := by
      rw [setIntegral_congr_set (Icc_hi_ae d)]
      exact setIntegral_eq_zero_of_forall_eq_zero (fun t ht => hzero t ht)
    rw [h2, add_zero]
    have hsub := Slk_sub (n := n) (k := k) hQi hz3 hd
    rw [hd0, sub_zero] at hsub
    rw [hsub]
    apply setIntegral_mono_on (hQ'i.sub hQi).integrableOn (hEi.sub hQi).integrableOn
      measurableSet_Ico
    intro t ht
    have htI : t ∈ Icc D.lo D.hi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h3 := hdiff_le t htI
    have h4 := hflat t ⟨by linarith [ht.1], ht.2⟩
    have h5 : dist t d < r := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h6 := hball h5
    show Q' t - Q t ≤ QE D n k t - Q t
    linarith
  -- the gain
  refine improve2 hη hα hopt hQ'r hQ'm hcif' hLml hLQ ?_
  have hUi := U_integrable hIC
  have hLi := monoLip_integrable hLml
  have hA := (thetaQ_integrable hQm hQr)
  have hA' := (thetaQ_integrable hQ'm hQ'r)
  have h0 : Integrable (fun θ => α * θ * Q θ + (1 - α) * U θ) D.law :=
    ((hA.const_mul α).add (hUi.const_mul (1 - α))).congr
      (ae_of_all _ fun θ => by simp only [Pi.add_apply]; ring)
  have h1 : Integrable (fun θ => α * θ * Q' θ + (1 - α) * L θ) D.law :=
    ((hA'.const_mul α).add (hLi.const_mul (1 - α))).congr
      (ae_of_all _ fun θ => by simp only [Pi.add_apply]; ring)
  have hmomi : Integrable (fun t => t * (Q' t - Q t)) D.law :=
    (hA'.sub hA).congr (ae_of_all _ fun θ => by simp only [Pi.sub_apply]; ring)
  have hdi : Integrable (fun t => Q' t - Q t) D.law := hQ'i.sub hQi
  have hLU : ∀ t ∈ Icc D.lo D.hi, Q' t - Q t ≤ L t - U t := by
    intro t ht
    have hut := hIC.2.1 t ht
    simp only [hL', hQ', sqL, sqQ]
    split_ifs with h1 h2
    · rcases le_total (U t) (v - ℓ) with h3 | h3
      · rw [min_eq_left h3]; linarith [min_le_left (Q t) (v - ℓ)]
      · rw [min_eq_right h3, min_eq_right (by linarith)]; linarith
    · linarith
    · linarith [le_max_left (U t) (v - ℓ + η * h)]
  have hgain1 : ∫ t, (α * (t * (Q' t - Q t)) + (1 - α) * (Q' t - Q t)) ∂D.law ≤
      obj D α Q' L - obj D α Q U := by
    unfold obj
    rw [← integral_sub h1 h0]
    apply integral_mono_ae ((hmomi.const_mul α).add (hdi.const_mul (1 - α))) (h1.sub h0)
    filter_upwards [ae_mem D] with t ht
    have := mul_le_mul_of_nonneg_left (hLU t ht) (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
    simp only [Pi.add_apply, Pi.sub_apply]
    nlinarith
  have hgain2 : ∫ t, (α * (t * (Q' t - Q t)) + (1 - α) * (Q' t - Q t)) ∂D.law =
      α * ∫ t, t * (Q' t - Q t) ∂D.law := by
    rw [integral_add (hmomi.const_mul α) (hdi.const_mul (1 - α)), integral_const_mul,
      integral_const_mul]
    have hm : ∫ t, (Q' t - Q t) ∂D.law = 0 := hφℓ
    rw [hm, mul_zero, add_zero]
  have hηℓ : η * (ℓ / η) = ℓ := mul_div_cancel₀ ℓ hη.ne'
  obtain ⟨p, hp⟩ : ∃ p, p = d - h + ℓ / η := ⟨_, rfl⟩
  have hpd : p < d := by
    have : ℓ / η < h := by rw [div_lt_iff₀ hη]; linarith
    linarith
  have hpdh : d - h < p := by have := div_pos hℓ0' hη; linarith
  have hmom : ∫ t, t * (Q' t - Q t) ∂D.law = ∫ t, (t - p) * (Q' t - Q t) ∂D.law := by
    have : (fun t => t * (Q' t - Q t)) = fun t => (t - p) * (Q' t - Q t) + p * (Q' t - Q t) := by
      funext t; ring
    rw [this, integral_add ((hmomi.sub (hdi.const_mul p)).congr
      (ae_of_all _ fun t => by simp only [Pi.sub_apply]; ring)) (hdi.const_mul p),
      integral_const_mul]
    have hm : ∫ t, (Q' t - Q t) ∂D.law = 0 := hφℓ
    rw [hm, mul_zero, add_zero]
  have hgi : Integrable (fun t => (t - p) * (Q' t - Q t)) D.law :=
    (hmomi.sub (hdi.const_mul p)).congr (ae_of_all _ fun t => by simp only [Pi.sub_apply]; ring)
  have hgnn : ∀ᵐ t ∂D.law, 0 ≤ (t - p) * (Q' t - Q t) := by
    filter_upwards [ae_mem D, ae_ne d] with t ht htd
    rw [sqQ_sub hflat hah htd]
    split_ifs with h1 h2
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (by linarith [min_le_left (Q t) (v - ℓ)])
    · have : η * (t - (d - h)) - ℓ = η * (t - p) := by
        rw [hp]; linear_combination hηℓ
      rw [this, show (t - p) * (η * (t - p)) = η * (t - p) ^ 2 by ring]; positivity
    · simp
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 = p + (d - p) / 3 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = p + 2 * (d - p) / 3 := ⟨_, rfl⟩
  have hpos2 : 0 < ∫ t, (t - p) * (Q' t - Q t) ∂D.law := by
    have hsub : ∫ t in Icc p1 p2, (t - p) * (Q' t - Q t) ∂D.law ≤
        ∫ t, (t - p) * (Q' t - Q t) ∂D.law := setIntegral_le_integral hgi hgnn
    have heq : ∫ t in Icc p1 p2, (t - p) * (Q' t - Q t) ∂D.law =
        ∫ t in Icc p1 p2, η * (t - p) ^ 2 ∂D.law := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      have h1 : ¬ t < d - h := by linarith [ht.1]
      have h2 : t ≤ d := by linarith [ht.2]
      simp only [hQ', sqQ, if_neg h1, if_pos h2]
      rw [hflat t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      have e : v - ℓ + η * (t - (d - h)) - v = η * (t - p) := by
        rw [hp]; linear_combination hηℓ
      rw [e]; ring
    have hp12 : p1 < p2 := by rw [hp1, hp2]; linarith
    have hp2p : 0 < p2 - p := by rw [hp2]; linarith
    have := setIntegral_pos_of_contOn (D := D) (g := fun t => η * (t - p) ^ 2)
      (x := p1) (y := p2) (t1 := p2) (by rw [hp1]; linarith) hp12
      (by rw [hp2]; linarith) (by fun_prop) (fun t _ => by positivity) ⟨hp12.le, le_rfl⟩
      (by positivity)
    linarith
  have := mul_pos hα.1 hpos2
  rw [← hmom] at this
  linarith

end Squeeze

end SMInfra

-- ==== S2e

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-- a slack component `(c, d)` of an optimum, on which `U = Q` -/
structure SlackComp (D : ValueDist) (η α : ℝ) (n k : ℕ) (Q U : ℝ → ℝ) (c d : ℝ) : Prop where
  hk : 1 ≤ k
  hkn : k < n
  hη : 0 < η
  hα : α ∈ Ioo (0:ℝ) 1
  hopt : IsOptimal D η α n k Q U
  hc : D.lo ≤ c
  hcd : c < d
  hd : d ≤ D.hi
  hc0 : Slk D n k Q c = 0
  hd0 : Slk D n k Q d = 0
  hJ : ∀ t ∈ Ioo c d, 0 < Slk D n k Q t
  hUQ : ∀ t ∈ Ioo c d, U t = Q t

lemma frf_two {η A B s p1 p2 : ℝ} (hη : 0 < η) (h12 : p1 < p2)
    (heq : frf A B η s p1 = frf A B η s p2) (hA : frf A B η s p1 ≠ A)
    (hB : frf A B η s p1 ≠ B) : False := by
  have key : ∀ t, frf A B η s t ≠ A → frf A B η s t ≠ B → frf A B η s t = B - η * (s - t) := by
    intro t h1 h2
    unfold frf at *
    rcases le_total A (min B (B - η * (s - t))) with h3 | h3
    · rw [max_eq_right h3] at h2 ⊢
      rcases le_total B (B - η * (s - t)) with h4 | h4
      · rw [min_eq_left h4] at h2; exact absurd rfl h2
      · rw [min_eq_right h4]
    · rw [max_eq_left h3] at h1; exact absurd rfl h1
  have e1 := key p1 hA hB
  have e2 := key p2 (heq ▸ hA) (heq ▸ hB)
  rw [e1, e2] at heq
  have : η * p1 = η * p2 := by linarith
  have := mul_left_cancel₀ hη.ne' this
  linarith

namespace SlackComp
variable {η α : ℝ} {n k : ℕ} {Q U : ℝ → ℝ} {c d : ℝ} (S : SlackComp D η α n k Q U c d)
include S

lemma lip {t t' : ℝ} (ht : t ∈ Ioo c d) (ht' : t' ∈ Ioo c d) (h : t ≤ t') :
    0 ≤ Q t' - Q t ∧ Q t' - Q t ≤ η * (t' - t) := by
  obtain ⟨⟨-, -, -, hIC⟩, -⟩ := S.hopt
  have hI : ∀ u ∈ Ioo c d, u ∈ Icc D.lo D.hi := fun u hu =>
    ⟨S.hc.trans hu.1.le, hu.2.le.trans S.hd⟩
  have := hIC.1 t (hI t ht) t' (hI t' ht') h
  rw [S.hUQ t ht, S.hUQ t' ht'] at this
  exact this

lemma frf_window {x y : ℝ} (hx : c < x) (hxy : x < y) (hy : y < d) :
    ∃ s ∈ Icc (x + (Q y - Q x) / η) y, ∀ t ∈ Icc x y, Q t = frf (Q x) (Q y) η s t := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id S.hopt
  have hη := S.hη
  have hmem : ∀ t ∈ Icc x y, t ∈ Ioo c d := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI : ∀ t ∈ Icc x y, t ∈ Icc D.lo D.hi := fun t ht =>
    ⟨S.hc.trans (hmem t ht).1.le, (hmem t ht).2.le.trans S.hd⟩
  have hlip : ∀ t ∈ Icc x y, ∀ t' ∈ Icc x y, t ≤ t' → Q t' - Q t ≤ η * (t' - t) :=
    fun t ht t' ht' h => (S.lip (hmem t ht) (hmem t' ht') h).2
  have hxI : x ∈ Icc x y := ⟨le_rfl, hxy.le⟩
  have hyI : y ∈ Icc x y := ⟨hxy.le, le_rfl⟩
  have hxy' := S.lip (hmem x hxI) (hmem y hyI) hxy.le
  obtain ⟨s0, hs0d⟩ : ∃ s0, s0 = x + (Q y - Q x) / η := ⟨_, rfl⟩
  rw [← hs0d]
  have hηs0 : η * (s0 - x) = Q y - Q x := by
    rw [hs0d, add_sub_cancel_left, mul_div_cancel₀ _ hη.ne']
  have hs0 : s0 ≤ y := by nlinarith [hxy'.2]
  have hs0x : x ≤ s0 := by nlinarith [hxy'.1]
  have hs0Q : ∀ t ∈ Icc x y, Q t ≤ frf (Q x) (Q y) η s0 t := by
    intro t ht; unfold frf
    have e : Q y - η * (s0 - t) = Q x + η * (t - x) := by linear_combination -1 * hηs0
    rw [e]
    refine le_max_of_le_right (le_min ?_ ?_)
    · have := S.lip (hmem t ht) (hmem y hyI) ht.2; linarith
    · have := hlip x hxI t ht ht.1; linarith
  have hA : ∀ t ∈ Icc x y, Q x ≤ Q t := fun t ht => by
    have := S.lip (hmem x hxI) (hmem t ht) ht.1; linarith
  obtain ⟨s, hs, hmass, hor⟩ := window_lemma (D := D) hη (S.hc.trans hx.le) hxy
    (hy.le.trans S.hd) (hQm.mono fun t ht => hI t ht) hlip hA hs0 hs0Q
  refine ⟨s, hs, ?_⟩
  rcases hor with hmom | hfrf
  swap
  · exact hfrf
  exfalso
  have hQi := Q_integrable hQm hQr
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxy.le)
    (Slk_continuous (n := n) (k := k) hQi).continuousOn
  have hδ : 0 < Slk D n k Q z := S.hJ z (hmem z hz)
  set σ := min (Slk D n k Q z) 1 with hσ
  have hσ0 : 0 < σ := lt_min hδ one_pos
  have hAB : Q x ≤ Q y := by linarith [hxy'.1]
  have hGx : frf (Q x) (Q y) η s x = Q x := by
    apply le_antisymm _ (frf_ge _ _)
    calc frf (Q x) (Q y) η s x ≤ frf (Q x) (Q y) η s0 x := frf_anti_s hη.le x hs.1
      _ = Q x := by
        unfold frf
        rw [show Q y - η * (s0 - x) = Q x by linarith, min_eq_right hAB, max_self]
  refine window_perturb (D := D) (G := frf (Q x) (Q y) η s) S.hη S.hα S.hopt
    (S.hc.trans hx.le) hxy (hy.le.trans S.hd) hσ0 (min_le_right _ _)
    ((frf_mono hη.le s).monotoneOn _) (fun t _ t' _ h => frf_lip hη.le s h)
    (frf_continuous s).continuousOn
    (fun t ht => (hQr x (hI x hxI)).1.trans (frf_ge s t)) (fun t _ => frf_le hAB s t)
    (frf_of_ge hAB hη.le hs.2) (S.hUQ y (hmem y hyI))
    (Or.inr ⟨hGx, S.hUQ x (hmem x hxI)⟩) hmass hmom ?_
  intro θ hθ
  have h1 : σ * D.law.real (Ico x θ) ≤ σ * 1 :=
    mul_le_mul_of_nonneg_left measureReal_le_one hσ0.le
  have h2 : Slk D n k Q z ≤ Slk D n k Q θ := hzmin hθ
  have h3 : σ ≤ Slk D n k Q z := min_le_left _ _
  linarith

lemma flat_exists {θ y0 : ℝ} (hθ : c < θ) (hθy : θ < y0) (hy : y0 < d)
    (hnf : Q y0 - Q θ < η * (y0 - θ)) :
    ∃ p1 p2, c < p1 ∧ p1 < p2 ∧ p2 < d ∧ Q p1 = Q p2 := by
  have hη := S.hη
  obtain ⟨s, hs, hfrf⟩ := S.frf_window hθ hθy hy
  have hmon := S.lip ⟨hθ, by linarith⟩ ⟨by linarith, hy⟩ hθy.le
  have hAB : Q θ ≤ Q y0 := by linarith [hmon.1]
  have hq : (Q y0 - Q θ) / η < y0 - θ := by rw [div_lt_iff₀ hη]; linarith
  have hq0 : 0 ≤ (Q y0 - Q θ) / η := div_nonneg (by linarith) hη.le
  rcases lt_or_eq_of_le hs.2 with hsy | hsy
  · refine ⟨s, y0, by linarith [hs.1], hsy, hy, ?_⟩
    rw [hfrf s ⟨by linarith [hs.1], hsy.le⟩, frf_of_ge hAB hη.le le_rfl]
  · refine ⟨θ, y0 - (Q y0 - Q θ) / η, hθ, by linarith, by linarith, ?_⟩
    have e2 := hfrf (y0 - (Q y0 - Q θ) / η) ⟨by linarith, by linarith⟩
    have f2 : frf (Q θ) (Q y0) η s (y0 - (Q y0 - Q θ) / η) = Q θ :=
      frf_of_le hη (by rw [hsy])
    rw [e2, f2]

lemma flat_extends {p1 p2 : ℝ} (hp1 : c < p1) (h12 : p1 < p2) (hp2 : p2 < d)
    (heq : Q p1 = Q p2) :
    (∀ x ∈ Ioc c p2, Q x = Q p1) ∨ (∀ y ∈ Ico p1 d, Q y = Q p1) := by
  have hη := S.hη
  have hmid : ∀ t ∈ Icc p1 p2, Q t = Q p1 := by
    intro t ht
    have a1 := S.lip ⟨hp1, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1
    have a2 := S.lip ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith, hp2⟩ ht.2
    linarith [a1.1, a2.1]
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hxne⟩, ⟨y, hy, hyne⟩⟩ := hcon
  have hxp : x < p1 := by
    by_contra h; push Not at h; exact hxne (hmid x ⟨h, hx.2⟩)
  have hyp : p2 < y := by
    by_contra h; push Not at h; exact hyne (hmid y ⟨hy.1, h⟩)
  obtain ⟨s, -, hfrf⟩ := S.frf_window hx.1 (by linarith) hy.2
  have e1 := hfrf p1 ⟨hxp.le, by linarith⟩
  have e2 := hfrf p2 ⟨by linarith, hyp.le⟩
  exact frf_two hη h12 (by rw [← e1, ← e2, heq]) (by rw [← e1]; exact fun h => hxne h.symm)
    (by rw [← e1]; exact fun h => hyne h.symm)

lemma kill_left_le {b w : ℝ} (hcb : c < b) (hbd : b < d) (hflat : ∀ t ∈ Ioc c b, Q t = w)
    (hw : w ≤ QE D n k c) : False := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id S.hopt
  have hQi := Q_integrable hQm hQr
  have hsub := Slk_sub (n := n) (k := k) hQi hcb.le (hbd.le.trans S.hd)
  have hbI : b ∈ Icc D.lo D.hi := ⟨by linarith [S.hc], hbd.le.trans S.hd⟩
  have hnn : 0 ≤ ∫ t in Ico c b, (QE D n k t - Q t) ∂D.law := by
    apply setIntegral_nonneg measurableSet_Ico
    intro t ht
    have h1 := QE_mono (D := D) S.hk S.hkn ht.1
    have h2 := hQm ⟨S.hc.trans ht.1, by linarith [ht.2, S.hd]⟩ hbI ht.2.le
    rw [hflat b ⟨hcb, le_rfl⟩] at h2
    show 0 ≤ QE D n k t - Q t
    linarith
  have := S.hJ b ⟨hcb, hbd⟩
  rw [S.hc0] at hsub
  linarith

lemma left_val {b w : ℝ} (hlo : D.lo < c) (hcb : c < b) (hbd : b < d)
    (hflat : ∀ t ∈ Ioc c b, Q t = w) : w ≤ QE D n k c := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id S.hopt
  have hη := S.hη
  have hcI : c ∈ Icc D.lo D.hi := ⟨S.hc, by linarith [S.hd]⟩
  have hUc : U c = w := by
    have hle : U c ≤ w := by
      have := (hIC.1 c hcI b ⟨by linarith, hbd.le.trans S.hd⟩ hcb.le).1
      rw [S.hUQ b ⟨hcb, hbd⟩, hflat b ⟨hcb, le_rfl⟩] at this; linarith
    by_contra hne
    have hlt : U c < w := lt_of_le_of_ne hle hne
    set t := c + min (b - c) ((w - U c) / (2 * η)) with ht
    have hm1 : min (b - c) ((w - U c) / (2 * η)) ≤ b - c := min_le_left _ _
    have hm2 : min (b - c) ((w - U c) / (2 * η)) ≤ (w - U c) / (2 * η) := min_le_right _ _
    have hm0 : 0 < min (b - c) ((w - U c) / (2 * η)) :=
      lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have htJ : t ∈ Ioo c d := ⟨by linarith, by linarith⟩
    have := (hIC.1 c hcI t ⟨by linarith, by linarith [S.hd]⟩ (by linarith)).2
    rw [S.hUQ t htJ, hflat t ⟨by linarith, by linarith⟩] at this
    rw [le_div_iff₀ (by linarith)] at hm2
    nlinarith
  rw [← hUc]
  by_contra hgt
  push Not at hgt
  set x := c - min (c - D.lo) ((U c - QE D n k c) / (2 * η)) with hx
  have hm1 : min (c - D.lo) ((U c - QE D n k c) / (2 * η)) ≤ c - D.lo := min_le_left _ _
  have hm2 : min (c - D.lo) ((U c - QE D n k c) / (2 * η)) ≤ (U c - QE D n k c) / (2 * η) :=
    min_le_right _ _
  have hm0 : 0 < min (c - D.lo) ((U c - QE D n k c) / (2 * η)) :=
    lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have hxI : x ∈ Icc D.lo D.hi := ⟨by linarith, by linarith [hcI.2]⟩
  have h1 := (hIC.1 x hxI c hcI (by linarith)).2
  have h2 := hIC.2.1 x hxI
  have h3 := Slk_zero_left S.hk S.hkn hQr hQm hcif hxI.1 (by linarith) hcI.2 S.hc0
  rw [le_div_iff₀ (by linarith)] at hm2
  nlinarith

end SlackComp

end SMInfra

-- ==== S2f

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

namespace SlackComp
variable {η α : ℝ} {n k : ℕ} {Q U : ℝ → ℝ} {c d : ℝ} (S : SlackComp D η α n k Q U c d)
include S

lemma QE_gt_of_right_flat {a w : ℝ} (hca : c < a) (had : a < d) (hflat : ∀ t ∈ Ico a d, Q t = w) :
    w < QE D n k d := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id S.hopt
  have hQi := Q_integrable hQm hQr
  by_contra hle; push Not at hle
  have hsub := Slk_sub (n := n) (k := k) hQi had.le S.hd
  have : ∫ t in Ico a d, (QE D n k t - Q t) ∂D.law ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ico
    intro t ht
    have := QE_mono (D := D) S.hk S.hkn ht.2.le
    rw [hflat t ht]; linarith
  have := S.hJ a ⟨hca, had⟩
  rw [S.hd0] at hsub
  linarith

lemma jump {t : ℝ} (ht : t ∈ Ioc d D.hi) : QE D n k d ≤ Q t := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id S.hopt
  exact Slk_zero_right S.hk S.hkn hQr hQm hcif (S.hc.trans S.hcd.le) ht.1 ht.2 S.hd0

/-- (S-a) a right flat preceded by strictly lower allocations -/
lemma kill_right_a {x0 a w : ℝ} (hcx : c < x0) (hxa : x0 < a) (had : a < d)
    (hflat : ∀ t ∈ Ico a d, Q t = w) (hx0 : Q x0 < w) : False := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id S.hopt
  have hx0I : x0 ∈ Icc D.lo D.hi := ⟨S.hc.trans hcx.le, by linarith [S.hd]⟩
  have hv : 0 < w := lt_of_le_of_lt (hQr x0 hx0I).1 hx0
  refine squeeze S.hk S.hkn S.hη S.hα S.hopt (x0 := x0) (ℓ0 := w - Q x0) (S.hc.trans hcx.le) hxa
    had S.hd hflat (fun t ht => S.hUQ t ⟨by linarith [ht.1], ht.2⟩) hv
    (S.QE_gt_of_right_flat (by linarith) had hflat) (fun t ht => S.jump ht) S.hd0
    (fun t ht => S.hJ t ⟨by linarith [ht.1], ht.2⟩) (by linarith) ?_
  intro ℓ hℓ θ hθ
  rw [setIntegral_eq_zero_of_forall_eq_zero]
  · exact Slk_nonneg S.hk S.hkn hQr hQm hcif ⟨hθ.1, by linarith [hθ.2, S.hd]⟩
  · intro t ht
    have := hQm ⟨ht.1, by linarith [ht.2, hθ.2, S.hd]⟩ hx0I (by linarith [ht.2, hθ.2])
    rw [min_eq_left (by linarith [hℓ.2])]; ring

/-- (S-b) a fully flat component starting at the bottom type -/
lemma kill_full_lo {w : ℝ} (hc : c = D.lo) (hw : 0 < w) (hflat : ∀ t ∈ Ioo c d, Q t = w) :
    False := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id S.hopt
  have hQi := Q_integrable hQm hQr
  have hEi : Integrable (QE D n k) D.law := integrable_of_contOn (QE_continuous n k).continuousOn
  set a := (c + d) / 2 with ha
  have hca : c < a := by linarith [S.hcd]
  have had : a < d := by linarith [S.hcd]
  have hEl : QE D n k D.lo = 0 := QE_lo S.hkn
  have hev : ∀ᶠ t in 𝓝 D.lo, QE D n k t < w / 2 :=
    (QE_continuous (D := D) n k).continuousAt.eventually (gt_mem_nhds (by rw [hEl]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set x0 := D.lo + min (r / 2) ((a - D.lo) / 2) with hx0
  have hm0 : 0 < min (r / 2) ((a - D.lo) / 2) := lt_min (by linarith) (by rw [← hc]; linarith)
  have hm1 : min (r / 2) ((a - D.lo) / 2) ≤ r / 2 := min_le_left _ _
  have hm2 : min (r / 2) ((a - D.lo) / 2) ≤ (a - D.lo) / 2 := min_le_right _ _
  have hcx : c < x0 := by rw [hc]; linarith
  have hxa : x0 < a := by rw [hc] at ha; linarith
  refine squeeze S.hk S.hkn S.hη S.hα S.hopt (a := a) (x0 := x0) (ℓ0 := w / 2) (by linarith) hxa
    had S.hd (fun t ht => hflat t ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => S.hUQ t ⟨by linarith [ht.1], ht.2⟩) hw
    (S.QE_gt_of_right_flat hca had (fun t ht => hflat t ⟨by linarith [ht.1], ht.2⟩))
    (fun t ht => S.jump ht) S.hd0 (fun t ht => S.hJ t ⟨by linarith [ht.1], ht.2⟩)
    (by linarith) ?_
  intro ℓ hℓ θ hθ
  have hθd : θ ≤ D.hi := by linarith [hθ.2, S.hd]
  have hsub := Slk_sub (n := n) (k := k) hQi hθ.1 hθd
  rw [← hc, S.hc0] at hsub
  rw [hc] at hsub
  have hSl : Slk D n k Q θ = ∫ t in Ico D.lo θ, (Q t - QE D n k t) ∂D.law := by
    rw [integral_sub hEi.integrableOn hQi.integrableOn] at hsub
    rw [integral_sub hQi.integrableOn hEi.integrableOn]
    linarith
  rw [hSl]
  have hmin : Integrable (fun t => min (Q t) (w - ℓ)) D.law :=
    (hQi.inf (integrable_const (w - ℓ))).congr (ae_of_all _ fun t => rfl)
  apply setIntegral_mono_on (hQi.sub hmin).integrableOn (hQi.sub hEi).integrableOn measurableSet_Ico
  intro t ht
  have hdist : dist t D.lo < r := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hθ.2]
  have hE := hball hdist
  have hEt : QE D n k t ≤ min (Q t) (w - ℓ) := by
    apply le_min _ (by linarith [hℓ.2])
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hEl]; exact (hQr D.lo ⟨le_rfl, D.lo_lt_hi.le⟩).1
    · rw [hflat t ⟨by rw [hc]; exact h, by linarith [ht.2, hθ.2]⟩]; linarith
  show Q t - min (Q t) (w - ℓ) ≤ Q t - QE D n k t
  linarith

end SlackComp

end SMInfra

-- ==== S2g

open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

namespace SlackComp
variable {η α : ℝ} {n k : ℕ} {Q U : ℝ → ℝ} {c d : ℝ} (S : SlackComp D η α n k Q U c d)
include S

/-- a flat at the bottom type below a higher allocation: rearrange on `[θ̲, y]` -/
lemma kill_left_lo {b w y : ℝ} (hc : c = D.lo) (hw : 0 < w) (hcb : c < b) (hby : b < y)
    (hyd : y < d) (hflat : ∀ t ∈ Ioc c b, Q t = w) (hy : Q y ≠ w) : False := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id S.hopt
  have hη := S.hη
  have hQi := Q_integrable hQm hQr
  have hEi : Integrable (QE D n k) D.law := integrable_of_contOn (QE_continuous n k).continuousOn
  have hyJ : y ∈ Ioo c d := ⟨by linarith, hyd⟩
  have hlo := S.hc
  have hI : ∀ t ∈ Icc D.lo y, t ∈ Icc D.lo D.hi := fun t ht => ⟨ht.1, by linarith [ht.2, S.hd]⟩
  have hyI : y ∈ Icc D.lo y := ⟨by linarith, le_rfl⟩
  have hlip : ∀ t ∈ Icc D.lo y, ∀ t' ∈ Icc D.lo y, t ≤ t' → Q t' - Q t ≤ η * (t' - t) := by
    intro t ht t' ht' h
    rcases eq_or_lt_of_le h with h1 | h1
    · rw [h1]; simp
    · have ht'J : t' ∈ Ioo c d := ⟨by rw [hc]; linarith [ht.1], by linarith [ht'.2]⟩
      have h2 := (hIC.1 t (hI t ht) t' (hI t' ht') h).2
      have hu := hIC.2.1 t (hI t ht)
      rw [S.hUQ t' ht'J] at h2; linarith
  have hbI : b ∈ Icc D.lo D.hi := ⟨by linarith, by linarith [S.hd]⟩
  have hQyw : w < Q y := by
    have := hQm hbI (hI y hyI) hby.le
    rw [hflat b ⟨hcb, le_rfl⟩] at this
    exact lt_of_le_of_ne this (Ne.symm hy)
  have hQy0 : 0 ≤ Q y := (hQr y (hI y hyI)).1
  have hs0Q : ∀ t ∈ Icc D.lo y, Q t ≤ frf 0 (Q y) η D.lo t := fun t ht => by
    rw [frf_of_ge hQy0 hη.le ht.1]; exact hQm (hI t ht) (hI y hyI) ht.2
  obtain ⟨s, hs, hmass, hor⟩ := window_lemma (D := D) hη le_rfl (by linarith) (by linarith [S.hd])
    (hQm.mono fun t ht => hI t ht) hlip (fun t ht => (hQr t (hI t ht)).1) (by linarith) hs0Q
  rcases hor with hmom | hfrf
  · -- the rearrangement strictly raises the first moment: perturb
    have hEl : QE D n k D.lo = 0 := QE_lo S.hkn
    have hev : ∀ᶠ t in 𝓝 D.lo, QE D n k t < w / 2 :=
      (QE_continuous (D := D) n k).continuousAt.eventually (gt_mem_nhds (by rw [hEl]; linarith))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set x1 := D.lo + min (r / 2) ((b - D.lo) / 2) with hx1
    have hm0 : 0 < min (r / 2) ((b - D.lo) / 2) := lt_min (by linarith) (by rw [← hc]; linarith)
    have hm1 : min (r / 2) ((b - D.lo) / 2) ≤ r / 2 := min_le_left _ _
    have hm2 : min (r / 2) ((b - D.lo) / 2) ≤ (b - D.lo) / 2 := min_le_right _ _
    have hx1b : x1 < b := by rw [hc] at hcb; linarith
    obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : x1 ≤ y))
      (Slk_continuous (n := n) (k := k) hQi).continuousOn
    have hδ : 0 < Slk D n k Q z := S.hJ z ⟨by rw [hc]; linarith [hz.1], by linarith [hz.2]⟩
    set σ := min (w / 2) (min (Slk D n k Q z) 1) with hσ
    have hσ0 : 0 < σ := lt_min (by linarith) (lt_min hδ one_pos)
    have hσw : σ ≤ w / 2 := min_le_left _ _
    have hσδ : σ ≤ Slk D n k Q z := (min_le_right _ _).trans (min_le_left _ _)
    have hσ1 : σ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    refine window_perturb (D := D) (G := frf 0 (Q y) η s) S.hη S.hα S.hopt le_rfl
      (by linarith) (by linarith [S.hd]) hσ0 hσ1
      ((frf_mono hη.le s).monotoneOn _) (fun t _ t' _ h => frf_lip hη.le s h)
      (frf_continuous s).continuousOn (fun t _ => frf_ge s t) (fun t _ => frf_le hQy0 s t)
      (frf_of_ge hQy0 hη.le hs.2) (S.hUQ y hyJ) (Or.inl rfl) hmass hmom ?_
    intro θ hθ
    by_cases hθx : θ ≤ x1
    · have hsub := Slk_sub (n := n) (k := k) hQi hθ.1 (by linarith [hθ.2, S.hd])
      rw [← hc, S.hc0] at hsub
      rw [hc] at hsub
      rw [integral_sub hEi.integrableOn hQi.integrableOn] at hsub
      have : σ * D.law.real (Ico D.lo θ) ≤ ∫ t in Ico D.lo θ, (Q t - QE D n k t) ∂D.law := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        apply setIntegral_mono_on_ae (integrableOn_const (by simp))
          (hQi.sub hEi).integrableOn measurableSet_Ico
        filter_upwards [ae_ne D.lo] with t htl ht
        have h1 : D.lo < t := lt_of_le_of_ne ht.1 (Ne.symm htl)
        have hdist : dist t D.lo < r := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]
        have := hball hdist
        show σ ≤ Q t - QE D n k t
        rw [hflat t ⟨by rw [hc]; exact h1, by linarith [ht.2]⟩]
        linarith
      rw [integral_sub hQi.integrableOn hEi.integrableOn] at this
      linarith
    · push Not at hθx
      have h1 : σ * D.law.real (Ico D.lo θ) ≤ σ * 1 :=
        mul_le_mul_of_nonneg_left measureReal_le_one hσ0.le
      have h2 : Slk D n k Q z ≤ Slk D n k Q θ := hzmin (show θ ∈ Icc x1 y from ⟨hθx.le, hθ.2⟩)
      linarith
  · -- `Q` itself is the profile: a flat at level `w ∉ {0, Q y}` is impossible
    have hp1 : (D.lo + b) / 2 ∈ Ioc c b := ⟨by rw [hc] at hcb ⊢; linarith, by rw [hc] at hcb; linarith⟩
    have e1 := hfrf ((D.lo + b) / 2) ⟨by rw [hc] at hcb; linarith, by rw [hc] at hcb; linarith⟩
    have e2 := hfrf b ⟨by linarith, hby.le⟩
    rw [hflat _ hp1] at e1
    rw [hflat _ ⟨hcb, le_rfl⟩] at e2
    exact frf_two hη (by rw [hc] at hcb; linarith : (D.lo + b) / 2 < b) (by rw [← e1, ← e2])
      (by rw [← e1]; exact hw.ne') (by rw [← e1]; exact fun h => hy h.symm)

/-- no flat at the left end of a slack component -/
lemma kill_left {b w : ℝ} (hcb : c < b) (hbd : b < d) (hflat : ∀ t ∈ Ioc c b, Q t = w) : False := by
  by_cases hlo : D.lo < c
  · exact S.kill_left_le hcb hbd hflat (S.left_val hlo hcb hbd hflat)
  have hc : c = D.lo := le_antisymm (not_lt.1 hlo) S.hc
  by_cases hw : w ≤ 0
  · exact S.kill_left_le hcb hbd hflat (hw.trans (QE_nonneg n k c))
  push Not at hw
  by_cases hex : ∃ y ∈ Ioo b d, Q y ≠ w
  · obtain ⟨y, hy, hyw⟩ := hex
    exact S.kill_left_lo hc hw hcb hy.1 hy.2 hflat hyw
  push Not at hex
  refine S.kill_full_lo hc hw fun t ht => ?_
  rcases le_or_gt t b with h | h
  · exact hflat t ⟨ht.1, h⟩
  · exact hex t ⟨h, ht.2⟩

end SlackComp

/-- **slack forces the full slope**: at an optimum, wherever (ĉIF) is slack, `U′(θ⁺) = η`. -/
theorem slack_slope_main {η α : ℝ} {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Ioo (0:ℝ) 1) {Q U : ℝ → ℝ} (hopt : IsOptimal D η α n k Q U)
    (hL6 : ∀ θ ∈ Icc D.lo D.hi, 0 < Slk D n k Q θ → U θ = Q θ)
    {θ : ℝ} (hθ : θ ∈ Ico D.lo D.hi) (hpos : 0 < Slk D n k Q θ) :
    HasDerivWithinAt U η (Ici θ) θ := by
  obtain ⟨⟨hQr, hQm, hcif, hIC⟩, -⟩ := id hopt
  have hlo0 := cif_binds_lo hk hkn hη hα hopt
  have hθI : θ ∈ Icc D.lo D.hi := ⟨hθ.1, hθ.2.le⟩
  obtain ⟨c, hc, hcθ, hc0, hcpos⟩ := slack_left hk hkn hQr hQm hcif hθI hpos hlo0
  obtain ⟨d, hθd, hd, hd0, hdpos⟩ := slack_right hk hkn hQr hQm hcif hθI hpos
  have hJ : ∀ t ∈ Ioo c d, 0 < Slk D n k Q t := by
    intro t ht
    rcases le_or_gt t θ with h | h
    · exact hcpos t ⟨ht.1, h⟩
    · exact hdpos t ⟨h.le, ht.2⟩
  have S : SlackComp D η α n k Q U c d :=
    { hk := hk, hkn := hkn, hη := hη, hα := hα, hopt := hopt, hc := hc, hcd := hcθ.trans hθd,
      hd := hd, hc0 := hc0, hd0 := hd0, hJ := hJ,
      hUQ := fun t ht => hL6 t ⟨hc.trans ht.1.le, ht.2.le.trans hd⟩ (hJ t ht) }
  by_contra hnd
  obtain ⟨y0, hy0, hy0lt⟩ : ∃ y0 ∈ Ioo θ d, U y0 - U θ < η * (y0 - θ) := by
    by_contra hcon
    push Not at hcon
    apply hnd
    have heq : ∀ y ∈ Ico θ d, U y = U θ + η * (y - θ) := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with h | h
      · rw [← h]; ring
      · have h1 := hcon y ⟨h, hy.2⟩
        have h2 := (hIC.1 θ hθI y ⟨by linarith [hy.1, hθ.1], by linarith [hy.2]⟩ hy.1).2
        linarith
    have hlin : HasDerivWithinAt (fun y => U θ + η * (y - θ)) η (Ici θ) θ := by
      have := ((hasDerivAt_id θ).sub_const θ).const_mul η |>.const_add (U θ)
      simpa using this.hasDerivWithinAt
    apply hlin.congr_of_eventuallyEq _ (by ring)
    filter_upwards [Ico_mem_nhdsGE hθd] with y hy
    exact heq y hy
  have hθJ : θ ∈ Ioo c d := ⟨hcθ, hθd⟩
  have hy0J : y0 ∈ Ioo c d := ⟨by linarith [hy0.1], hy0.2⟩
  rw [S.hUQ y0 hy0J, S.hUQ θ hθJ] at hy0lt
  obtain ⟨p1, p2, hp1, h12, hp2, hpeq⟩ := S.flat_exists hcθ hy0.1 hy0.2 hy0lt
  rcases S.flat_extends hp1 h12 hp2 hpeq with hL | hR
  · exact S.kill_left (b := p2) (hp1.trans h12) hp2 hL
  · by_cases hx : ∃ x0 ∈ Ioo c p1, Q x0 < Q p1
    · obtain ⟨x0, hx0, hx0lt⟩ := hx
      exact S.kill_right_a hx0.1 hx0.2 (h12.trans hp2) hR hx0lt
    push Not at hx
    refine S.kill_left (b := p1) (w := Q p1) hp1 (h12.trans hp2) fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]
    · have a1 := hx t ⟨ht.1, h⟩
      have a2 := (S.lip ⟨ht.1, by linarith [ht.2]⟩ ⟨hp1, by linarith⟩ ht.2).1
      linarith

end SMInfra

open CHMSPricing.SpmMatroid StratMisrep in
theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : StratMisrep.IsOptimal D η α n k Q U)
    (θ : ℝ) (hθ : θ ∈ Set.Ico D.lo D.hi)
    (hslack : StratMisrep.cumAlloc D Q θ - StratMisrep.cumAlloc D (StratMisrep.QE D n k) θ < 0) :
    HasDerivWithinAt U η (Set.Ici θ) θ := by
  refine SMInfra.slack_slope_main hk hkn hη hα hopt (fun t ht hp => ?_) hθ
    (by unfold SMInfra.Slk; linarith)
  exact (StratMisrep.lemma_6 D n k η α hk hkn hη hα Q U hopt t ht
    (by unfold SMInfra.Slk at hp; linarith)).1
