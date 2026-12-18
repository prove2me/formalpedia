-- Prove2me | solution 1 for StratMisrep.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:44:49.787464+00:00
-- url     : https://prove2.me/submissions/3f168b6f-98a9-43ee-8dcf-0add3042ae14

import Mathlib
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions
import Definitions.hex_c8.hex_a3.Def_StratMisrep_Replica
import Definitions.hex_7b.hex_ac.Def_StratMisrep_Valpha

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


open MeasureTheory Set Filter Topology

namespace SMInfra

/-! ## Exponential smallness of the binomial point mass away from its mean -/

lemma binom_term_le {M j : ℕ} (hj : j ≤ M) {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 < l) :
    (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) ≤ (p * l + (1 - p)) ^ M / l ^ j := by
  rw [le_div_iff₀ (pow_pos hl j), add_pow]
  have hq : 0 ≤ 1 - p := by linarith
  have := Finset.single_le_sum (f := fun i => (p * l) ^ i * (1 - p) ^ (M - i) * (M.choose i : ℝ))
    (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  calc (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) * l ^ j
      = (p * l) ^ j * (1 - p) ^ (M - j) * (M.choose j : ℝ) := by rw [mul_pow]; ring
    _ ≤ _ := this

noncomputable def hlam (n k : ℕ) (a l : ℝ) : ℝ := (1 + a * (l - 1)) ^ n / l ^ k

lemma hlam_one (n k : ℕ) (a : ℝ) : hlam n k a 1 = 1 := by simp [hlam]

lemma hlam_deriv (n k : ℕ) (a : ℝ) : HasDerivAt (hlam n k a) ((n : ℝ) * a - k) 1 := by
  have h1 : HasDerivAt (fun l : ℝ => (1 + a * (l - 1)) ^ n) ((n : ℝ) * a) 1 := by
    have := (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul a |>.const_add 1).fun_pow n
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun l : ℝ => l ^ k) (k : ℝ) 1 := (hasDerivAt_pow k 1).congr_deriv (by simp)
  have := h1.div h2 (by simp)
  exact this.congr_deriv (by simp)

lemma exists_lam_gt {n k : ℕ} {a : ℝ} (hneg : (n : ℝ) * a - k < 0) :
    ∃ l, 1 < l ∧ hlam n k a l < 1 := by
  have hd := hasDerivAt_iff_tendsto_slope.1 (hlam_deriv n k a)
  have h2 : Tendsto (slope (hlam n k a) 1) (𝓝[>] 1) (𝓝 ((n : ℝ) * a - k)) :=
    hd.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
  have h3 := h2.eventually (gt_mem_nhds hneg)
  obtain ⟨l, hl, hl1⟩ := (h3.and self_mem_nhdsWithin).exists
  refine ⟨l, hl1, ?_⟩
  rw [slope_def_field, hlam_one] at hl
  have : 0 < l - 1 := by linarith
  have := (div_neg_iff.1 hl)
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

lemma exists_lam_lt {n k : ℕ} {a : ℝ} (hpos : 0 < (n : ℝ) * a - k) :
    ∃ l, 0 < l ∧ l < 1 ∧ hlam n k a l < 1 := by
  have hd := hasDerivAt_iff_tendsto_slope.1 (hlam_deriv n k a)
  have h2 : Tendsto (slope (hlam n k a) 1) (𝓝[<] 1) (𝓝 ((n : ℝ) * a - k)) :=
    hd.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
  have h3 := h2.eventually (lt_mem_nhds hpos)
  have h4 : ∀ᶠ l in 𝓝[<] (1 : ℝ), 0 < l :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨l, ⟨hl, hl1⟩, hl0⟩ := ((h3.and self_mem_nhdsWithin).and h4).exists
  refine ⟨l, hl0, mem_Iio.1 hl1, ?_⟩
  rw [slope_def_field, hlam_one] at hl
  have : l - 1 < 0 := by linarith
  rcases (div_pos_iff.1 hl) with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

/-- the rewriting `u^(zn-2)/l^(zk-1) = (u^n/l^k)^z * (l/u^2)` -/
lemma pow_split {n k z : ℕ} (hz : 1 ≤ z) (hk : 1 ≤ k) (hkn : k < n) {u l : ℝ} (hu : 0 < u)
    (hl : 0 < l) : u ^ (z * n - 2) / l ^ (z * k - 1) = (u ^ n / l ^ k) ^ z * (l / u ^ 2) := by
  have h1 : u ^ (z * n - 2) * u ^ 2 = (u ^ n) ^ z := by
    rw [← pow_add, ← pow_mul, show z * n - 2 + 2 = n * z by
      have : 2 ≤ z * n := by nlinarith
      rw [Nat.sub_add_cancel this, mul_comm]]
  have h2 : l ^ (z * k - 1) * l = (l ^ k) ^ z := by
    rw [← pow_succ, ← pow_mul, show z * k - 1 + 1 = k * z by
      have : 1 ≤ z * k := by nlinarith
      rw [Nat.sub_add_cancel this, mul_comm]]
  have hu2 : u ^ 2 ≠ 0 := by positivity
  have hlk : l ^ (z * k - 1) ≠ 0 := by positivity
  rw [div_pow, ← h1, ← h2]
  field_simp

lemma pm_bound {n k z : ℕ} (hz : 1 ≤ z) (hk : 1 ≤ k) (hkn : k < n) {p l a ρ C0 : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 < l) (hu0 : 0 < p * l + (1 - p))
    (hub : p * l + (1 - p) ≤ 1 + a * (l - 1)) (hρ : hlam n k a l ≤ ρ)
    (hC : l / (p * l + (1 - p)) ^ 2 ≤ C0) :
    ((z * n - 2).choose (z * k - 1) : ℝ) * p ^ (z * k - 1) * (1 - p) ^ (z * n - 2 - (z * k - 1))
      ≤ C0 * ρ ^ z := by
  have hjM : z * k - 1 ≤ z * n - 2 := by
    have h1 : z * k < z * n := Nat.mul_lt_mul_of_pos_left hkn (by omega)
    have h2 : 1 ≤ z * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hbound := binom_term_le hjM hp0 hp1 hl
  rw [pow_split hz hk hkn hu0 hl] at hbound
  set u := p * l + (1 - p)
  have hq : u ^ n / l ^ k ≤ ρ := le_trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu0.le hub n) (by positivity)) hρ
  have hq0 : 0 ≤ u ^ n / l ^ k := by positivity
  calc _ ≤ (u ^ n / l ^ k) ^ z * (l / u ^ 2) := hbound
    _ ≤ ρ ^ z * C0 := mul_le_mul (pow_le_pow_left₀ hq0 hq z) hC (by positivity)
        (pow_nonneg (hq0.trans hq) z)
    _ = C0 * ρ ^ z := by ring

lemma Tder_eq {n k z : ℕ} (hz : 1 ≤ z) (hk : 1 ≤ k) (hkn : k < n) (x : ℝ) :
    Tder (z * n - 1) (z * k) x = ((z * n - 1 : ℕ) : ℝ) * (((z * n - 2).choose (z * k - 1) : ℝ) *
      (1 - x) ^ (z * k - 1) * (1 - (1 - x)) ^ (z * n - 2 - (z * k - 1))) := by
  have h1 : z * k < z * n := Nat.mul_lt_mul_of_pos_left hkn (by omega)
  have h2 : 1 ≤ z * k := Nat.one_le_iff_ne_zero.2 (by positivity)
  generalize z * n = N at h1 ⊢
  generalize z * k = K at h1 h2 ⊢
  rw [sub_sub_cancel]
  simp only [Tder, show N - 1 - 1 = N - 2 by omega, show N - 1 - K = N - 2 - (K - 1) by omega]
  ring

/-- **Away from the cutoff, `Q_{E,z}'` vanishes uniformly** (arXiv:2603.04173v1, p. 37): the
point mass `(zn−1)·C(zn−2, zk−1)(1−x)^{zk−1}x^{zn−zk−1}` is uniformly small for `x` at distance
`≥ δ` from `1 − k/n`, once `z` is large. -/
lemma Tder_small {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ Z : ℕ, ∀ z ≥ Z, ∀ x ∈ Icc (0 : ℝ) 1, δ ≤ |x - (1 - (k : ℝ) / n)| →
      Tder (z * n - 1) (z * k) x ≤ κ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set c : ℝ := (k : ℝ) / n with hc
  have hnc : (n : ℝ) * c = k := by rw [hc]; field_simp
  obtain ⟨lA, hlA, hρA⟩ := exists_lam_gt (n := n) (k := k) (a := c - δ) (by nlinarith)
  obtain ⟨lB, hlB0, hlB1, hρB⟩ := exists_lam_lt (n := n) (k := k) (a := c + δ) (by nlinarith)
  set ρ := max (max (hlam n k (c - δ) lA) (hlam n k (c + δ) lB)) 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := max_lt (max_lt hρA hρB) one_pos
  set C0 := max lA (1 / lB) with hC0
  have hC0pos : 0 < C0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlim := tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < κ / (n * C0) by positivity))
  obtain ⟨Z0, hZ0⟩ := eventually_atTop.1 hev
  refine ⟨max Z0 1, fun z hz x hx hxδ => ?_⟩
  have hz1 : 1 ≤ z := le_trans (le_max_right _ _) hz
  have hzZ : (z : ℝ) * ρ ^ z < κ / (n * C0) := hZ0 z (le_trans (le_max_left _ _) hz)
  set p := 1 - x with hp
  have hp0 : 0 ≤ p := by linarith [hx.2]
  have hp1 : p ≤ 1 := by linarith [hx.1]
  have hm : ((z * n - 1 : ℕ) : ℝ) ≤ (z : ℝ) * n := by
    have : z * n - 1 ≤ z * n := Nat.sub_le _ _
    exact_mod_cast this
  have hkey : ((z * n - 2).choose (z * k - 1) : ℝ) * p ^ (z * k - 1) *
      (1 - p) ^ (z * n - 2 - (z * k - 1)) ≤ C0 * ρ ^ z := by
    rcases le_abs'.1 hxδ with h | h
    · have hpa : c + δ ≤ p := by rw [hp]; linarith
      have hu0 : lB ≤ p * lB + (1 - p) := by nlinarith
      have hupos : 0 < p * lB + (1 - p) := lt_of_lt_of_le hlB0 hu0
      refine pm_bound hz1 hk hkn hp0 hp1 hlB0 hupos (a := c + δ) (by nlinarith)
        (le_trans (le_max_right _ _) (le_max_left _ _)) ?_
      refine le_trans ?_ (le_max_right _ _)
      rw [div_le_div_iff₀ (by positivity) hlB0]
      have := mul_le_mul hu0 hu0 hlB0.le hupos.le
      nlinarith
    · have hpa : p ≤ c - δ := by rw [hp]; linarith
      have hu1 : 1 ≤ p * lA + (1 - p) := by nlinarith
      have hlA0 : 0 < lA := by linarith
      refine pm_bound hz1 hk hkn hp0 hp1 hlA0 (by linarith) (a := c - δ) (by nlinarith)
        (le_trans (le_max_left _ _) (le_max_left _ _)) ?_
      refine le_trans ?_ (le_max_left _ _)
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul hu1 hu1 zero_le_one (by linarith)
      nlinarith
  have hT := Tder_eq hz1 hk hkn x
  rw [← hp] at hT
  rw [hT]
  have hbin0 : 0 ≤ ((z * n - 2).choose (z * k - 1) : ℝ) * p ^ (z * k - 1) *
      (1 - p) ^ (z * n - 2 - (z * k - 1)) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  calc _ ≤ ((z : ℝ) * n) * (C0 * ρ ^ z) := mul_le_mul hm hkey hbin0 (by positivity)
    _ = (n * C0) * ((z : ℝ) * ρ ^ z) := by ring
    _ ≤ (n * C0) * (κ / (n * C0)) := by
        exact mul_le_mul_of_nonneg_left hzZ.le (by positivity)
    _ = κ := by field_simp

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

section Cert3
variable {α η s m r : ℝ} {n k : ℕ} {Q U : ℝ → ℝ}

noncomputable def Kc3 (D : ValueDist) (α η s m r : ℝ) (n k : ℕ) : ℝ :=
  ∫ θ, Mw3 α s m r θ * QE D n k θ ∂D.law + η * ∫ θ, cw3 α s m r θ * (θ - s) ∂D.law

noncomputable def S1_3 (D : ValueDist) (α s m r : ℝ) (n k : ℕ) (Q : ℝ → ℝ) : ℝ :=
  ∫ θ, Mw3 α s m r θ * (QE D n k θ - Q θ) ∂D.law

noncomputable def S2_3 (D : ValueDist) (α s m r : ℝ) (Q U : ℝ → ℝ) : ℝ :=
  ∫ θ, (Mw3 α s m r θ - α * θ) * (Q θ - U θ) ∂D.law

noncomputable def S3_3 (D : ValueDist) (α η s m r : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ θ, Gw η s D.hi U θ * cw3 α s m r θ ∂D.law

lemma obj_identity3 (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi)
    (hC : ∫ θ, cw3 α s m r θ ∂D.law = 0) (hadm : Admissible D η n k Q U) :
    obj D α Q U = Kc3 D α η s m r n k - S1_3 D α s m r n k Q - S2_3 D α s m r Q U
      - S3_3 D α η s m r U := by
  obtain ⟨hQr, hmono, _, hIC⟩ := hadm
  have hEc : ContinuousOn (QE D n k) (Icc D.lo D.hi) := (QE_continuous n k).continuousOn
  have hUc := IC_continuousOn hIC
  obtain ⟨BE, hBE⟩ := bdd_of_contOn hEc
  obtain ⟨BU, hBU⟩ := bdd_of_contOn hUc
  obtain ⟨BG, hBG⟩ := bdd_of_contOn (Gw_cont (D := D) hIC hs).continuousOn
  have hMm := (Mw3_measurable α s m r).aestronglyMeasurable (μ := D.law)
  have hcm := (cw3_measurable α s m r).aestronglyMeasurable (μ := D.law)
  have hEm := aesm_of_contOn (D := D) hEc
  have hUm := aesm_of_contOn (D := D) hUc
  have hQm := Q_aesm (D := D) hmono
  have hBM := Mw3_bdd (D := D) (s := s) (m := m) (r := r) hα hα1
  have hBc := cw3_bdd (D := D) (s := s) (m := m) (r := r) hα hα1
  have hA : Integrable (fun θ => Mw3 α s m r θ * QE D n k θ) D.law :=
    integrable_mul_of_bdd hMm hEm _ _ hBM hBE
  have hB : Integrable (fun θ => cw3 α s m r θ * (θ - s)) D.law :=
    integrable_mul_of_bdd hcm (by fun_prop) _ (D.hi + |s|) hBc (fun θ hθ => by
      have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
      rw [abs_le]; constructor <;> linarith [hθ.2, abs_nonneg s, le_abs_self s, neg_abs_le s])
  have hC1 : Integrable (fun θ => Mw3 α s m r θ * (QE D n k θ - Q θ)) D.law :=
    integrable_mul_of_bdd hMm (hEm.sub hQm) _ (BE + 1) hBM (fun θ hθ => by
      have := hQr θ hθ; have := hBE θ hθ
      rw [abs_le] at *; constructor <;> linarith)
  have hD1 : Integrable (fun θ => (Mw3 α s m r θ - α * θ) * (Q θ - U θ)) D.law :=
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
  have hE1 : Integrable (fun θ => Gw η s D.hi U θ * cw3 α s m r θ) D.law :=
    integrable_mul_of_bdd (Gw_cont hIC hs).aestronglyMeasurable hcm _ _ hBG hBc
  have hF1 : Integrable (fun θ => U s * cw3 α s m r θ) D.law :=
    (integrable_of_bdd hcm _ hBc).const_mul _
  unfold obj
  rw [integral_congr_ae ((ae_mem D).mono fun θ hθ =>
    lagr_pointwise3 (Q := Q) (U := U) (α := α) (η := η) (m := m) (r := r) hs hθ (QE D n k))]
  have e1 : ∫ θ, (Mw3 α s m r θ * QE D n k θ + η * (cw3 α s m r θ * (θ - s))
        - Mw3 α s m r θ * (QE D n k θ - Q θ) - (Mw3 α s m r θ - α * θ) * (Q θ - U θ)
        - Gw η s D.hi U θ * cw3 α s m r θ + U s * cw3 α s m r θ) ∂D.law =
      ∫ θ, (Mw3 α s m r θ * QE D n k θ + η * (cw3 α s m r θ * (θ - s))
        - Mw3 α s m r θ * (QE D n k θ - Q θ) - (Mw3 α s m r θ - α * θ) * (Q θ - U θ)
        - Gw η s D.hi U θ * cw3 α s m r θ) ∂D.law + ∫ θ, U s * cw3 α s m r θ ∂D.law :=
    integral_add ((((hA.add (hB.const_mul η)).sub hC1).sub hD1).sub hE1) hF1
  have e2 : ∫ θ, (Mw3 α s m r θ * QE D n k θ + η * (cw3 α s m r θ * (θ - s))
        - Mw3 α s m r θ * (QE D n k θ - Q θ) - (Mw3 α s m r θ - α * θ) * (Q θ - U θ)
        - Gw η s D.hi U θ * cw3 α s m r θ) ∂D.law =
      ∫ θ, (Mw3 α s m r θ * QE D n k θ + η * (cw3 α s m r θ * (θ - s))
        - Mw3 α s m r θ * (QE D n k θ - Q θ) - (Mw3 α s m r θ - α * θ) * (Q θ - U θ)) ∂D.law
        - ∫ θ, Gw η s D.hi U θ * cw3 α s m r θ ∂D.law :=
    integral_sub (((hA.add (hB.const_mul η)).sub hC1).sub hD1) hE1
  have e3 : ∫ θ, (Mw3 α s m r θ * QE D n k θ + η * (cw3 α s m r θ * (θ - s))
        - Mw3 α s m r θ * (QE D n k θ - Q θ) - (Mw3 α s m r θ - α * θ) * (Q θ - U θ)) ∂D.law =
      ∫ θ, (Mw3 α s m r θ * QE D n k θ + η * (cw3 α s m r θ * (θ - s))
        - Mw3 α s m r θ * (QE D n k θ - Q θ)) ∂D.law
        - ∫ θ, (Mw3 α s m r θ - α * θ) * (Q θ - U θ) ∂D.law :=
    integral_sub ((hA.add (hB.const_mul η)).sub hC1) hD1
  have e4 : ∫ θ, (Mw3 α s m r θ * QE D n k θ + η * (cw3 α s m r θ * (θ - s))
        - Mw3 α s m r θ * (QE D n k θ - Q θ)) ∂D.law =
      ∫ θ, (Mw3 α s m r θ * QE D n k θ + η * (cw3 α s m r θ * (θ - s))) ∂D.law
        - ∫ θ, Mw3 α s m r θ * (QE D n k θ - Q θ) ∂D.law :=
    integral_sub (hA.add (hB.const_mul η)) hC1
  have e5 : ∫ θ, (Mw3 α s m r θ * QE D n k θ + η * (cw3 α s m r θ * (θ - s))) ∂D.law =
      ∫ θ, Mw3 α s m r θ * QE D n k θ ∂D.law + ∫ θ, η * (cw3 α s m r θ * (θ - s)) ∂D.law :=
    integral_add hA (hB.const_mul η)
  rw [e1, e2, e3, e4, e5, integral_const_mul, integral_const_mul, hC]
  unfold Kc3 S1_3 S2_3 S3_3
  ring

lemma cw3_mono (hα : 0 < α) {θ θ' : ℝ} (h1 : s ≤ θ) (h2 : θ ≤ θ') (h3 : θ' < r) :
    cw3 α s m r θ ≤ cw3 α s m r θ' := by
  rw [cw3_mid h1 (lt_of_le_of_lt h2 h3), cw3_mid (h1.trans h2) h3]
  have : α * θ ≤ α * θ' := mul_le_mul_of_nonneg_left h2 hα.le
  linarith [max_le_max (show m - α * θ' ≤ m - α * θ by linarith) (le_refl (0:ℝ))]

lemma cw3_integrable (hα : 0 < α) (hα1 : α < 1) : Integrable (cw3 α s m r) D.law :=
  integrable_of_bdd (cw3_measurable α s m r).aestronglyMeasurable _ (cw3_bdd hα hα1)

lemma Cfun3_nonneg (hα : 0 < α) (hα1 : α < 1) (hsr : s ≤ r)
    (hC : ∫ θ, cw3 α s m r θ ∂D.law = 0) {x : ℝ} :
    0 ≤ ∫ θ in Ici x, cw3 α s m r θ ∂D.law := by
  have hci : Integrable (cw3 α s m r) D.law := cw3_integrable hα hα1
  have hsplit : ∫ θ in Ici x, cw3 α s m r θ ∂D.law = - ∫ θ in Iio x, cw3 α s m r θ ∂D.law := by
    have := integral_add_compl (μ := D.law) (measurableSet_Ici (a := x)) hci
    rw [compl_Ici, hC] at this; linarith
  by_cases hxs : x ≤ s
  · rw [hsplit, setIntegral_eq_zero_of_forall_eq_zero
      (fun θ (hθ : θ ∈ Iio x) => cw3_of_lt (lt_of_lt_of_le hθ.out hxs))]
    simp
  push Not at hxs
  by_cases hxr : r ≤ x
  · rw [setIntegral_eq_zero_of_forall_eq_zero
      (fun θ (hθ : θ ∈ Ici x) => cw3_of_ge_r (hxr.trans hθ.out) (hsr.trans (hxr.trans hθ.out)))]
  push Not at hxr
  by_cases hcx : 0 ≤ cw3 α s m r x
  · apply setIntegral_nonneg measurableSet_Ici
    intro θ hθ
    by_cases hθr : θ < r
    · exact hcx.trans (cw3_mono hα hxs.le hθ hθr)
    · rw [cw3_of_ge_r (not_lt.1 hθr) (hsr.trans (not_lt.1 hθr))]
  · push Not at hcx
    rw [hsplit, neg_nonneg]
    apply setIntegral_nonpos measurableSet_Iio
    intro θ hθ
    by_cases hθs : θ < s
    · rw [cw3_of_lt hθs]
    · push Not at hθs
      exact (cw3_mono hα hθs (le_of_lt hθ.out) hxr).trans hcx.le

lemma Cpos3 (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi) (hrh : r ≤ D.hi)
    (hC : ∫ θ, cw3 α s m r θ ∂D.law = 0) {x : ℝ} (hx : x ∈ Ioo s r) :
    0 < ∫ θ in Ici x, cw3 α s m r θ ∂D.law := by
  have hci : Integrable (cw3 α s m r) D.law := cw3_integrable hα hα1
  have hs0 : ∫ θ in Ici s, cw3 α s m r θ ∂D.law = 0 := by
    have := integral_add_compl (μ := D.law) (measurableSet_Ici (a := s)) hci
    rw [compl_Ici, hC, setIntegral_eq_zero_of_forall_eq_zero
      (fun θ (hθ : θ ∈ Iio s) => cw3_of_lt hθ.out)] at this
    linarith
  have hsplit := tail_sub hci hx.1.le
  rw [hs0] at hsplit
  by_cases hcx : 0 ≤ cw3 α s m r x
  · set x' := (x + r) / 2
    have hxx' : x < x' := by simp only [x']; linarith [hx.2]
    have hx'r : x' < r := by simp only [x']; linarith [hx.2]
    have hcx' : 0 < cw3 α s m r x' := by
      rw [cw3_mid (hx.1.le.trans hxx'.le) hx'r]
      rw [cw3_mid hx.1.le hx.2] at hcx
      by_cases hm : m - α * x' ≤ 0
      · rw [max_eq_right hm]; linarith
      · push Not at hm
        have : α * x < α * x' := mul_lt_mul_of_pos_left hxx' hα
        rw [max_eq_left hm.le]
        rw [max_eq_left (by linarith)] at hcx
        linarith
    have h1 := tail_sub hci hxx'.le
    have h2 : 0 ≤ ∫ θ in Ico x x', cw3 α s m r θ ∂D.law :=
      setIntegral_nonneg measurableSet_Ico (fun θ hθ =>
        hcx.trans (cw3_mono hα hx.1.le hθ.1 (hθ.2.trans hx'r)))
    have h1' := tail_sub hci hx'r.le
    have hr0 : ∫ θ in Ici r, cw3 α s m r θ ∂D.law = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun θ (hθ : θ ∈ Ici r) =>
        cw3_of_ge_r hθ.out (hs.1.trans (hx.1.le.trans (hx.2.le.trans hθ.out)) |> fun _ =>
          (le_trans (hx.1.le.trans hx.2.le) hθ.out)))
    have h3 : cw3 α s m r x' * (D.law (Ico x' r)).toReal ≤ ∫ θ in Ico x' r, cw3 α s m r θ ∂D.law := by
      have := setIntegral_mono_on (μ := D.law) (f := fun _ => cw3 α s m r x') (g := cw3 α s m r)
        (s := Ico x' r) (integrableOn_const (by simp)) hci.integrableOn measurableSet_Ico
        (fun θ hθ => cw3_mono hα (hx.1.le.trans hxx'.le) hθ.1 hθ.2)
      rw [setIntegral_const, smul_eq_mul, Measure.real] at this; linarith
    have hpos : 0 < D.law (Ico x' r) :=
      law_Ico_pos (D := D) (hs.1.trans (hx.1.le.trans hxx'.le)) hx'r hrh
    have : 0 < (D.law (Ico x' r)).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have : 0 < cw3 α s m r x' * (D.law (Ico x' r)).toReal := mul_pos hcx' this
    linarith
  · push Not at hcx
    have h3 : ∫ θ in Ico s x, cw3 α s m r θ ∂D.law ≤ cw3 α s m r x * (D.law (Ico s x)).toReal := by
      have := setIntegral_mono_on (μ := D.law) (g := fun _ => cw3 α s m r x) (f := cw3 α s m r)
        (s := Ico s x) hci.integrableOn (integrableOn_const (by simp)) measurableSet_Ico
        (fun θ hθ => cw3_mono hα hθ.1 hθ.2.le hx.2)
      rw [setIntegral_const, smul_eq_mul, Measure.real] at this; linarith
    have hpos := law_Ico_pos (D := D) hs.1 hx.1 (hx.2.le.trans hrh)
    have : 0 < (D.law (Ico s x)).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have : cw3 α s m r x * (D.law (Ico s x)).toReal < 0 := mul_neg_of_neg_of_pos hcx this
    linarith

lemma S2_3_nonneg (hα1 : α < 1) (hadm : Admissible D η n k Q U) : 0 ≤ S2_3 D α s m r Q U := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_mem D] with θ hθ
  exact mul_nonneg (Mw3_sub_nonneg hα1) (by linarith [hadm.2.2.2.2.1 θ hθ])

lemma S1_3_eq (hα : 0 < α) (hα1 : α < 1) (hJ : α * s + (1 - α) ≤ m) (hsr : s ≤ r)
    (hJr : m ≤ α * r + (1 - α)) (hadm : Admissible D η n k Q U) :
    S1_3 D α s m r n k Q = Mw3 α s m r D.lo * Dfun D n k Q D.lo +
      ∫ x in Ioc D.lo D.hi, Dfun D n k Q x ∂(MwS3 hα.le hJ hsr hJr hα1.le).measure := by
  have hQi := Q_integrable hadm.2.1 hadm.1
  have hEi := integrable_of_contOn (D := D) (QE_continuous (D := D) n k).continuousOn
  have := stieltjes_fubini (D := D) (MwS3 hα.le hJ hsr hJr hα1.le) (hEi.sub hQi)
  unfold S1_3 Dfun
  rw [setIntegral_Ici_lo]
  exact this

lemma Mw3_lo_nonneg (hα : 0 < α) (hα1 : α < 1) : 0 ≤ Mw3 α s m r D.lo := by
  unfold Mw3; split_ifs
  · nlinarith [D.lo_nonneg]
  · exact le_trans (mul_nonneg hα.le D.lo_nonneg) (le_max_right _ _)
  · nlinarith [D.lo_nonneg]

lemma S1_3_nonneg (hα : 0 < α) (hα1 : α < 1) (hJ : α * s + (1 - α) ≤ m) (hsr : s ≤ r)
    (hJr : m ≤ α * r + (1 - α)) (hadm : Admissible D η n k Q U) : 0 ≤ S1_3 D α s m r n k Q := by
  rw [S1_3_eq hα hα1 hJ hsr hJr hadm]
  apply add_nonneg
  · exact mul_nonneg (Mw3_lo_nonneg hα hα1) (Dfun_nonneg hadm ⟨le_rfl, D.lo_lt_hi.le⟩)
  · exact setIntegral_nonneg measurableSet_Ioc (fun x hx => Dfun_nonneg hadm ⟨hx.1.le, hx.2⟩)

lemma S3_3_eq (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi) (hIC : ICcond D η Q U) :
    S3_3 D α η s m r U = ∫ x in Ioc D.lo D.hi, (∫ θ in Ici x, cw3 α s m r θ ∂D.law)
      ∂(GwS (D := D) hIC hs).measure := by
  have hci : Integrable (cw3 α s m r) D.law := cw3_integrable hα hα1
  have := stieltjes_fubini (D := D) (GwS hIC hs) hci
  have h0 : (GwS (D := D) hIC hs) D.lo = 0 := Gw_of_le hs hs.1
  unfold S3_3
  refine this.trans ?_
  rw [h0, zero_mul, zero_add]

lemma S3_3_nonneg (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi) (hsr : s ≤ r)
    (hC : ∫ θ, cw3 α s m r θ ∂D.law = 0) (hadm : Admissible D η n k Q U) :
    0 ≤ S3_3 D α η s m r U := by
  rw [S3_3_eq hα hα1 hs hadm.2.2.2]
  exact setIntegral_nonneg measurableSet_Ioc (fun x _ => Cfun3_nonneg hα hα1 hsr hC)

lemma cert_le3 (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi) (hJ : α * s + (1 - α) ≤ m)
    (hsr : s ≤ r) (hJr : m ≤ α * r + (1 - α))
    (hC : ∫ θ, cw3 α s m r θ ∂D.law = 0) (hadm : Admissible D η n k Q U) :
    obj D α Q U ≤ Kc3 D α η s m r n k := by
  rw [obj_identity3 hα hα1 hs hC hadm]
  linarith [S1_3_nonneg hα hα1 hJ hsr hJr hadm, S2_3_nonneg (s := s) (m := m) (r := r) hα1 hadm,
    S3_3_nonneg hα hα1 hs hsr hC hadm]

end Cert3

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

section Cert3
variable {α η s m r : ℝ} {n k : ℕ} {Q U : ℝ → ℝ}

lemma cert_eq3 (hα : 0 < α) (hα1 : α < 1) (hs : s ∈ Icc D.lo D.hi) (hsr : s ≤ r)
    (hrh : r ≤ D.hi) (hJ : α * s + (1 - α) ≤ m) (hJr : m ≤ α * r + (1 - α))
    (hm : 0 < m) (hC : ∫ θ, cw3 α s m r θ ∂D.law = 0) (hadm : Admissible D η n k Q U)
    (heq : Kc3 D α η s m r n k ≤ obj D α Q U) :
    (∀ x ∈ Icc D.lo s, Dfun D n k Q x = 0) ∧
    (∀ x ∈ Icc D.lo D.hi, s ≤ x → m ≤ α * x → x ≤ r → Dfun D n k Q x = 0) ∧
    (∀ x ∈ Icc r D.hi, Dfun D n k Q x = 0) ∧
    (∀ᵐ θ ∂D.law, θ ∈ Icc D.lo D.hi → (θ < s ∨ (θ < r ∧ α * θ < m) ∨ r ≤ θ) → Q θ = U θ) ∧
    (∀ θ ∈ Icc s r, U θ = U s + η * (θ - s)) := by
  have hid := obj_identity3 hα hα1 hs hC hadm
  have h1 := S1_3_nonneg hα hα1 hJ hsr hJr hadm
  have h2 := S2_3_nonneg (s := s) (m := m) (r := r) hα1 hadm
  have h3 := S3_3_nonneg hα hα1 hs hsr hC hadm
  have hS1 : S1_3 D α s m r n k Q = 0 := by linarith
  have hS2 : S2_3 D α s m r Q U = 0 := by linarith
  have hS3 : S3_3 D α η s m r U = 0 := by linarith
  obtain ⟨hQr, hmono, hCIF, hIC⟩ := hadm
  have hadm' : Admissible D η n k Q U := ⟨hQr, hmono, hCIF, hIC⟩
  have hQi := Q_integrable hmono hQr
  have hEi := integrable_of_contOn (D := D) (QE_continuous (D := D) n k).continuousOn
  have hDc : Continuous (Dfun D n k Q) := tail_continuous (hEi.sub hQi)
  have hD0 : ∀ x ∈ Ioc D.lo D.hi, 0 ≤ Dfun D n k Q x :=
    fun x hx => Dfun_nonneg hadm' ⟨hx.1.le, hx.2⟩
  set W := MwS3 hα.le hJ hsr hJr hα1.le
  rw [S1_3_eq hα hα1 hJ hsr hJr hadm'] at hS1
  have hDlo0 := Dfun_nonneg (D := D) hadm' ⟨le_rfl, D.lo_lt_hi.le⟩
  have hI0 : 0 ≤ ∫ x in Ioc D.lo D.hi, Dfun D n k Q x ∂W.measure :=
    setIntegral_nonneg measurableSet_Ioc hD0
  have hMlo : 0 < Mw3 α s m r D.lo := by
    unfold Mw3; split_ifs
    · nlinarith [D.lo_nonneg]
    · exact lt_of_lt_of_le hm (le_max_left _ _)
    · nlinarith [D.lo_nonneg]
  have hI : ∫ x in Ioc D.lo D.hi, Dfun D n k Q x ∂W.measure = 0 := by
    nlinarith [mul_nonneg hMlo.le hDlo0]
  have hDlo : Dfun D n k Q D.lo = 0 := by
    have : Mw3 α s m r D.lo * Dfun D n k Q D.lo = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have key : ∀ x0 ∈ Ioo D.lo D.hi, ∀ x1, x1 < x0 → D.lo ≤ x1 →
      (∀ x ∈ Ioo x1 x0, Mw3 α s m r x0 - Mw3 α s m r x = α * (x0 - x)) →
      Dfun D n k Q x0 = 0 := by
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
    have hb := stj_bound (D := D) W hDc hD0 hI (hlo1.trans (le_max_left _ _))
      hxx0.le hx0.2.le hc
    have hmid : x ∈ Ioo x1 x0 ∨ x = x1 := by
      rcases eq_or_lt_of_le (le_max_left x1 (x0 - δ / 2)) with h | h
      · exact Or.inr h.symm
      · exact Or.inl ⟨h, hxx0⟩
    have hW : W x0 - W x = α * (x0 - x) := by
      show Mw3 α s m r x0 - Mw3 α s m r x = α * (x0 - x)
      rcases hmid with h | h
      · exact hlin x h
      · have hrc : ContinuousWithinAt (Mw3 α s m r) (Ici x) x := Mw3_rightCont x
        have hlim : Tendsto (fun y => Mw3 α s m r x0 - α * (x0 - y)) (𝓝[>] x)
            (𝓝 (Mw3 α s m r x0 - α * (x0 - x))) := by
          apply Tendsto.mono_left _ nhdsWithin_le_nhds
          exact ((continuous_const.sub (continuous_const.mul
            (continuous_const.sub continuous_id))).tendsto x)
        have hev : (fun y => Mw3 α s m r x0 - α * (x0 - y)) =ᶠ[𝓝[>] x] Mw3 α s m r := by
          filter_upwards [Ioo_mem_nhdsGT hxx0] with y hy
          have := hlin y ⟨by rw [← h]; exact hy.1, hy.2⟩
          linarith
        have hlim2 : Tendsto (Mw3 α s m r) (𝓝[>] x) (𝓝 (Mw3 α s m r x)) :=
          (hrc.mono Ioi_subset_Ici_self).tendsto
        have := tendsto_nhds_unique (hlim.congr' hev) hlim2
        linarith
    rw [hW] at hb
    have : 0 < Dfun D n k Q x0 / 2 * (α * (x0 - x)) :=
      mul_pos (by linarith) (mul_pos hα (by linarith))
    linarith
  -- Dfun = 0 on [r, hi]
  have hDr : ∀ x ∈ Icc r D.hi, Dfun D n k Q x = 0 := by
    rcases eq_or_lt_of_le hrh with hrh' | hrh'
    · intro x hx
      have : x = D.hi := le_antisymm hx.2 (hrh'.symm ▸ hx.1)
      rw [this]; exact tail_hi _
    have hzero : ∀ x0 ∈ Ioo r D.hi, Dfun D n k Q x0 = 0 := by
      intro x0 hx0
      refine key x0 ⟨(hs.1.trans hsr).trans_lt hx0.1, hx0.2⟩ r hx0.1 (hs.1.trans hsr)
        (fun y hy => ?_)
      have hy1 : ¬ y < s := not_lt.2 (hsr.trans hy.1.le)
      have hy2 : ¬ x0 < s := not_lt.2 (hsr.trans hx0.1.le)
      have hy3 : ¬ y < r := not_lt.2 hy.1.le
      have hy4 : ¬ x0 < r := not_lt.2 hx0.1.le
      simp only [Mw3, hy1, hy2, hy3, hy4, if_false]; ring
    exact zero_on_Icc_of_Ioo hDc hrh' hzero
  refine ⟨?_, ?_, hDr, ?_, ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with h | hlo
    · rw [← h]; exact hDlo
    · have hlos : D.lo < s := hlo.trans_le hx.2
      have hzero : ∀ x0 ∈ Ioo D.lo s, Dfun D n k Q x0 = 0 := by
        intro x0 hx0
        refine key x0 ⟨hx0.1, hx0.2.trans_le hs.2⟩ D.lo hx0.1 le_rfl (fun y hy => ?_)
        have hy' : y < s := hy.2.trans hx0.2
        simp only [Mw3, hy', hx0.2, if_true]; ring
      exact zero_on_Icc_of_Ioo hDc hlos hzero x hx
  · intro x hx hsx hmx hxr
    rcases eq_or_lt_of_le hxr with h | hxr'
    · exact hDr x ⟨h.ge, hx.2⟩
    · have hzero : ∀ x0 ∈ Ioo x r, Dfun D n k Q x0 = 0 := by
        intro x0 hx0
        refine key x0 ⟨hx.1.trans_lt hx0.1, hx0.2.trans_le hrh⟩ x hx0.1 hx.1 (fun y hy => ?_)
        have hy1 : ¬ y < s := not_lt.2 (hsx.trans hy.1.le)
        have hy2 : ¬ x0 < s := not_lt.2 (hsx.trans hx0.1.le)
        have hay : m ≤ α * y := hmx.trans (mul_le_mul_of_nonneg_left hy.1.le hα.le)
        have hax : m ≤ α * x0 := hmx.trans (mul_le_mul_of_nonneg_left hx0.1.le hα.le)
        have hy3 : y < r := hy.2.trans hx0.2
        simp only [Mw3, hy1, hy2, hy3, hx0.2, if_false, if_true, max_eq_right hay,
          max_eq_right hax]; ring
      exact zero_on_Icc_of_Ioo hDc hxr' hzero x ⟨le_rfl, hxr'.le⟩
  · -- S2 = 0
    obtain ⟨BU, hBU⟩ := bdd_of_contOn (D := D) (IC_continuousOn hIC)
    have hS2i : Integrable (fun θ => (Mw3 α s m r θ - α * θ) * (Q θ - U θ)) D.law :=
      integrable_mul_of_bdd
        (((Mw3_measurable α s m r).aestronglyMeasurable).sub (by fun_prop))
        ((Q_aesm hmono).sub (aesm_of_contOn (IC_continuousOn hIC)))
        (|m| + α * D.hi + 1 + α * D.hi) (1 + BU)
        (fun θ hθ => by
          have := Mw3_bdd (D := D) (s := s) (m := m) (r := r) hα hα1 θ hθ
          have h0 : 0 ≤ θ := D.lo_nonneg.trans hθ.1
          have h1 : α * θ ≤ α * D.hi := mul_le_mul_of_nonneg_left hθ.2 hα.le
          have h2 : 0 ≤ α * θ := mul_nonneg hα.le h0
          rw [abs_le] at *; constructor <;> linarith)
        (fun θ hθ => by
          have := hQr θ hθ
          have := hBU θ hθ
          rw [abs_le] at *; constructor <;> linarith)
    unfold S2_3 at hS2
    have hae := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [ae_mem D] with θ hθ
      exact mul_nonneg (Mw3_sub_nonneg hα1) (by linarith [hIC.2.1 θ hθ])) hS2i).1 hS2
    filter_upwards [hae] with θ hθ hθI hcase
    have hpos : 0 < Mw3 α s m r θ - α * θ := by
      rcases hcase with h | h | h
      · simp only [Mw3, h, if_true]; linarith
      · unfold Mw3; split_ifs with h' h''
        · linarith
        · linarith [le_max_left m (α * θ), h.2]
        · exact absurd h.1 h''
      · have h' : ¬ θ < s := not_lt.2 (hsr.trans h)
        have h'' : ¬ θ < r := not_lt.2 h
        simp only [Mw3, h', h'', if_false]; linarith
    have := hθ
    simp only [Pi.zero_apply] at this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · -- S3 = 0
    rw [S3_3_eq hα hα1 hs hIC] at hS3
    have hci : Integrable (cw3 α s m r) D.law := cw3_integrable hα hα1
    have hCc : Continuous (fun x => ∫ θ in Ici x, cw3 α s m r θ ∂D.law) := tail_continuous hci
    have hG0 : ∀ θ ∈ Icc s r, Gw η s D.hi U θ = 0 := by
      rcases eq_or_lt_of_le hsr with hsr' | hsr'
      · intro θ hθ
        have : θ = s := le_antisymm (hθ.2.trans hsr'.ge) hθ.1
        rw [this]; exact Gw_of_le hs le_rfl
      have hconst : ∀ x ∈ Ioo s r, ∀ y ∈ Ioo s r, x ≤ y →
          Gw η s D.hi U y = Gw η s D.hi U x := by
        intro x hx y hy hxy
        obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxy)
          hCc.continuousOn
        have hzI : z ∈ Ioo s r := ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
        have hc0 := Cpos3 hα hα1 hs hrh hC hzI
        have hb := stj_bound (D := D) (GwS hIC hs) hCc
          (fun x _ => Cfun3_nonneg hα hα1 hsr hC) hS3
          (hs.1.trans hx.1.le) hxy (hy.2.le.trans hrh)
          (fun θ hθ => hzmin ⟨hθ.1.le, hθ.2⟩)
        have hmono := Gw_mono (D := D) hIC hs hxy
        have : (GwS hIC hs) y - (GwS hIC hs) x ≤ 0 := by
          by_contra hne; push Not at hne
          have := mul_pos hc0 hne; linarith
        change Gw η s D.hi U y - Gw η s D.hi U x ≤ 0 at this
        linarith
      set θm := (s + r) / 2
      have hθm : θm ∈ Ioo s r := ⟨by simp only [θm]; linarith, by simp only [θm]; linarith⟩
      have hzero : ∀ x ∈ Ioo s r, Gw η s D.hi U x - Gw η s D.hi U θm = 0 := by
        intro x hx
        rcases le_total x θm with h | h
        · rw [hconst x hx θm hθm h]; ring
        · rw [hconst θm hθm x hx h]; ring
      have hall := zero_on_Icc_of_Ioo ((Gw_cont hIC hs).sub continuous_const) hsr' hzero
      have hsθ := hall s ⟨le_rfl, hsr⟩
      simp only [Pi.sub_apply] at hsθ
      rw [Gw_of_le hs le_rfl] at hsθ
      intro θ hθ
      have := hall θ hθ
      simp only [Pi.sub_apply] at this
      linarith
    intro θ hθ
    have := hG0 θ hθ
    rw [Gw_of_mem ⟨hθ.1, hθ.2.trans hrh⟩] at this
    linarith

end Cert3

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-! ## The three-cutoff candidate contest -/

lemma lip_glue {U : ℝ → ℝ} {a c d η : ℝ}
    (h1 : ∀ x y, a ≤ x → x ≤ y → y ≤ c → 0 ≤ U y - U x ∧ U y - U x ≤ η * (y - x))
    (h2 : ∀ x y, c ≤ x → x ≤ y → y ≤ d → 0 ≤ U y - U x ∧ U y - U x ≤ η * (y - x)) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ d → 0 ≤ U y - U x ∧ U y - U x ≤ η * (y - x) := by
  intro x y hx hxy hy
  by_cases hyc : y ≤ c
  · exact h1 x y hx hxy hyc
  by_cases hcx : c ≤ x
  · exact h2 x y hcx hxy hy
  push Not at hyc hcx
  have e1 := h1 x c hx hcx.le le_rfl
  have e2 := h2 c y le_rfl hyc.le hy
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]


noncomputable def Qc4 (D : ValueDist) (n k : ℕ) (η b s t θ : ℝ) : ℝ :=
  if θ < s then QE D n k θ else if θ < t then η * (θ - b) else QE D n k θ

noncomputable def Uc4 (D : ValueDist) (n k : ℕ) (η b s r θ : ℝ) : ℝ :=
  if θ < s then QE D n k θ else if θ ≤ r then η * (θ - b) else QE D n k θ

structure CandHyp4 (D : ValueDist) (n k : ℕ) (η b s t r : ℝ) : Prop where
  hk : 1 ≤ k
  hkn : k < n
  hη : 0 < η
  hs : D.lo ≤ s
  hst : s ≤ t
  htr : t ≤ r
  hrh : r ≤ D.hi
  hbs : b ≤ s
  hsE : QE D n k s ≤ η * (s - b)
  hsE' : D.lo < s → QE D n k s = η * (s - b)
  hlipL : ∀ x y, D.lo ≤ x → x ≤ y → y ≤ s → QE D n k y - QE D n k x ≤ η * (y - x)
  hlipR : ∀ x y, r ≤ x → x ≤ y → y ≤ D.hi → QE D n k y - QE D n k x ≤ η * (y - x)
  hrE : r < D.hi → QE D n k r = η * (r - b)
  hgap : ∀ θ ∈ Icc t r, η * (θ - b) ≤ QE D n k θ
  hG : ∀ x ∈ Icc s t, ∫ θ in Icc s x, (QE D n k θ - η * (θ - b)) ∂D.law ≤ 0
  hMB : ∫ θ in Icc s t, (QE D n k θ - η * (θ - b)) ∂D.law = 0

section Cand4
variable {n k : ℕ} {η b s t r : ℝ} (H : CandHyp4 D n k η b s t r)
include H

lemma c4_E01 (θ : ℝ) : 0 ≤ QE D n k θ ∧ QE D n k θ ≤ 1 :=
  ⟨QE_nonneg n k θ, QE_le_one' H.hk H.hkn θ⟩

lemma c4_range : ∀ θ ∈ Icc D.lo D.hi, 0 ≤ Qc4 D n k η b s t θ ∧ Qc4 D n k η b s t θ ≤ 1 := by
  intro θ hθ
  unfold Qc4
  split_ifs with h1 h2
  · exact c4_E01 H θ
  · push Not at h1
    have hgt := H.hgap t ⟨le_rfl, H.htr⟩
    have := (c4_E01 H t).2
    constructor
    · nlinarith [H.hη, H.hbs]
    · nlinarith [H.hη]
  · exact c4_E01 H θ

lemma c4_mono : MonotoneOn (Qc4 D n k η b s t) (Icc D.lo D.hi) := by
  have hEm := QE_mono (D := D) H.hk H.hkn
  have hgt := H.hgap t ⟨le_rfl, H.htr⟩
  intro x hx y hy hxy
  unfold Qc4
  by_cases hxs : x < s <;> by_cases hys : y < s <;> simp only [hxs, hys, if_true, if_false]
  · exact hEm hxy
  · push Not at hys
    have h1 := hEm hxs.le
    by_cases hyt : y < t
    · simp only [hyt, if_true]; nlinarith [H.hsE, H.hη]
    · simp only [hyt, if_false]; exact hEm hxy
  · exact absurd (lt_of_le_of_lt hxy hys) hxs
  · by_cases hxt : x < t <;> by_cases hyt : y < t <;> simp only [hxt, hyt, if_true, if_false]
    · nlinarith [H.hη]
    · push Not at hyt
      have := hEm hyt
      nlinarith [H.hη]
    · exact absurd (lt_of_le_of_lt hxy hyt) hxt
    · exact hEm hxy

lemma c4_diff (θ : ℝ) : QE D n k θ - Qc4 D n k η b s t θ =
    (Ico s t).indicator (fun θ => QE D n k θ - η * (θ - b)) θ := by
  unfold Qc4
  by_cases h1 : θ < s
  · simp [h1, indicator, show θ ∉ Ico s t from fun h => absurd h.1 (not_le.2 h1)]
  · by_cases h2 : θ < t
    · have : θ ∈ Ico s t := ⟨not_lt.1 h1, h2⟩
      simp [h1, h2, indicator, this]
    · simp [h1, h2, indicator, show θ ∉ Ico s t from fun h => h2 h.2]

lemma c4_gi : Integrable (fun θ => QE D n k θ - η * (θ - b)) D.law :=
  integrable_of_contOn (((QE_continuous n k).sub (by fun_prop : Continuous fun θ : ℝ => η * (θ - b)))).continuousOn

lemma c4_CIF : CIF D n k (Qc4 D n k η b s t) := by
  have hgi := c4_gi (D := D) H
  have hQi : Integrable (Qc4 D n k η b s t) D.law := Q_integrable (c4_mono H) (c4_range H)
  have hEi := integrable_of_contOn (D := D) (QE_continuous (D := D) n k).continuousOn
  have hMB : ∫ θ in Ico s t, (QE D n k θ - η * (θ - b)) ∂D.law = 0 := by
    rw [setIntegral_congr_set (Ico_ae_eq_Icc (μ := D.law))]; exact H.hMB
  unfold CIF
  intro θ hθ
  unfold cumAlloc
  rw [← sub_nonneg, ← integral_sub hEi.integrableOn hQi.integrableOn]
  simp_rw [c4_diff H]
  rw [setIntegral_indicator measurableSet_Ico]
  have ht : t ≤ D.hi := H.htr.trans H.hrh
  by_cases h1 : θ ≤ s
  · have : Icc θ D.hi ∩ Ico s t = Ico s t := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h3, h4⟩; exact ⟨⟨h1.trans h3, h4.le.trans ht⟩, h3, h4⟩
    rw [this, hMB]
  push Not at h1
  by_cases h2 : t ≤ θ
  · have : Icc θ D.hi ∩ Ico s t = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Ico, mem_empty_iff_false, iff_false, not_and]
      intro h3 _ h5; linarith [h3.1]
    rw [this]; simp
  push Not at h2
  have : Icc θ D.hi ∩ Ico s t = Ico θ t := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h3, _⟩, _, h5⟩; exact ⟨h3, h5⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4.le.trans ht⟩, h1.le.trans h3, h4⟩
  rw [this]
  have hsplit := tail_sub hgi h1.le
  have hsplit2 := tail_sub hgi h2.le
  have hsplit3 := tail_sub hgi (h1.le.trans h2.le)
  have hGx := H.hG θ ⟨h1.le, h2.le⟩
  rw [← setIntegral_congr_set (Ico_ae_eq_Icc (μ := D.law))] at hGx
  linarith

lemma c4_IC : ICcond D η (Qc4 D n k η b s t) (Uc4 D n k η b s r) := by
  have hEm := QE_mono (D := D) H.hk H.hkn
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    refine lip_glue (a := D.lo) (c := s) (d := D.hi) ?_
      (lip_glue (a := s) (c := r) (d := D.hi) ?_ ?_) x y hx.1 hxy hy.2
    · intro x y hx hxy hys
      rcases eq_or_lt_of_le hys with he | hlt
      · -- y = s
        rcases eq_or_lt_of_le (hxy.trans_eq he) with hxe | hxlt
        · rw [hxe, he]; simp
        · have hlos : D.lo < s := lt_of_le_of_lt hx hxlt
          have hUx : Uc4 D n k η b s r x = QE D n k x := by simp [Uc4, hxlt]
          have hUs : Uc4 D n k η b s r y = QE D n k y := by
            rw [he]; simp only [Uc4, lt_irrefl, if_false, if_pos (H.hst.trans H.htr)]
            exact (H.hsE' hlos).symm
          rw [hUx, hUs]
          exact ⟨by linarith [hEm hxy], H.hlipL x y hx hxy hys⟩
      · have hUx : Uc4 D n k η b s r x = QE D n k x := by simp [Uc4, lt_of_le_of_lt hxy hlt]
        have hUy : Uc4 D n k η b s r y = QE D n k y := by simp [Uc4, hlt]
        rw [hUx, hUy]
        exact ⟨by linarith [hEm hxy], H.hlipL x y hx hxy hys⟩
    · intro x y hsx hxy hyr
      have hUx : Uc4 D n k η b s r x = η * (x - b) := by
        simp [Uc4, not_lt.2 hsx, hxy.trans hyr]
      have hUy : Uc4 D n k η b s r y = η * (y - b) := by
        simp [Uc4, not_lt.2 (hsx.trans hxy), hyr]
      rw [hUx, hUy]
      constructor <;> nlinarith [H.hη]
    · intro x y hrx hxy hy
      rcases eq_or_lt_of_le hrx with he | hlt
      · -- x = r
        rcases eq_or_lt_of_le hxy with hxe | hxlt
        · rw [← hxe]; simp
        · have hrh : r < D.hi := lt_of_lt_of_le (he ▸ hxlt) hy
          have hUx : Uc4 D n k η b s r x = QE D n k x := by
            rw [← he]; simp only [Uc4, not_lt.2 (H.hst.trans H.htr), if_false, le_refl, if_true]
            exact (H.hrE hrh).symm
          have hUy : Uc4 D n k η b s r y = QE D n k y := by
            simp [Uc4, not_lt.2 ((H.hst.trans H.htr).trans (he ▸ hxlt).le), not_le.2 (he ▸ hxlt)]
          rw [hUx, hUy]
          exact ⟨by linarith [hEm hxy], H.hlipR x y hrx hxy hy⟩
      · have hUx : Uc4 D n k η b s r x = QE D n k x := by
          simp [Uc4, not_lt.2 ((H.hst.trans H.htr).trans hlt.le), not_le.2 hlt]
        have hUy : Uc4 D n k η b s r y = QE D n k y := by
          simp [Uc4, not_lt.2 ((H.hst.trans H.htr).trans (hlt.trans_le hxy).le),
            not_le.2 (hlt.trans_le hxy)]
        rw [hUx, hUy]
        exact ⟨by linarith [hEm hxy], H.hlipR x y hrx hxy hy⟩
  · intro θ hθ
    unfold Uc4 Qc4
    by_cases h1 : θ < s
    · simp [h1]
    · by_cases h2 : θ < t
      · simp [h1, h2, h2.le.trans H.htr]
      · by_cases h3 : θ ≤ r
        · simp only [h1, h2, h3, if_false, if_true]
          exact H.hgap θ ⟨not_lt.1 h2, h3⟩
        · simp [h1, h2, h3]
  · intro θ hθ hlt
    have hθs : s ≤ θ := by
      by_contra h; push Not at h
      simp [Uc4, Qc4, h] at hlt
    have hθt : t ≤ θ := by
      by_contra h; push Not at h
      simp [Uc4, Qc4, not_lt.2 hθs, h, h.le.trans H.htr] at hlt
    have hθr : θ < r := by
      by_contra h; push Not at h
      rcases eq_or_lt_of_le h with he | hgt
      · have hrh : r < D.hi := he ▸ hθ.2
        subst he
        have : Uc4 D n k η b s r r = Qc4 D n k η b s t r := by
          simp only [Uc4, Qc4, not_lt.2 hθs, if_false, le_refl, if_true, not_lt.2 hθt]
          exact (H.hrE hrh).symm
        linarith
      · have : Uc4 D n k η b s r θ = Qc4 D n k η b s t θ := by
          simp [Uc4, Qc4, not_lt.2 hθs, not_le.2 hgt, not_lt.2 hθt]
        linarith
    have hline : HasDerivWithinAt (fun y => η * (y - b)) η (Ici θ) θ := by
      have := ((hasDerivAt_id θ).sub_const b).const_mul η
      simpa using this.hasDerivWithinAt
    apply hline.congr_of_eventuallyEq
    · filter_upwards [inter_mem_nhdsWithin (Ici θ) (Iio_mem_nhds hθr), self_mem_nhdsWithin]
        with y hy hy'
      simp [Uc4, not_lt.2 (hθs.trans hy'.out), hy.2.out.le]
    · simp [Uc4, not_lt.2 hθs, hθr.le]

lemma c4_adm : Admissible D η n k (Qc4 D n k η b s t) (Uc4 D n k η b s r) :=
  ⟨c4_range H, c4_mono H, c4_CIF H, c4_IC H⟩

lemma c4_obj {α m : ℝ} (hα : 0 < α) (hα1 : α < 1) (hC : ∫ θ, cw3 α s m r θ ∂D.law = 0)
    (hmt : α * t ≤ m) (hmt' : t < r → m ≤ α * t) :
    obj D α (Qc4 D n k η b s t) (Uc4 D n k η b s r) = Kc3 D α η s m r n k := by
  have hsI : s ∈ Icc D.lo D.hi := ⟨H.hs, (H.hst.trans H.htr).trans H.hrh⟩
  rw [obj_identity3 hα hα1 hsI hC (c4_adm H)]
  have hS1 : S1_3 D α s m r n k (Qc4 D n k η b s t) = 0 := by
    unfold S1_3
    have : (fun θ => Mw3 α s m r θ * (QE D n k θ - Qc4 D n k η b s t θ)) =
        (Ico s t).indicator (fun θ => m * (QE D n k θ - η * (θ - b))) := by
      funext θ
      rw [c4_diff H]
      by_cases h : θ ∈ Ico s t
      · have h1 : ¬ θ < s := not_lt.2 h.1
        have h2 : α * θ ≤ m := le_trans (mul_le_mul_of_nonneg_left h.2.le hα.le) hmt
        have h3 : θ < r := lt_of_lt_of_le h.2 H.htr
        simp [indicator, h, Mw3, h1, h3, max_eq_left h2]
      · simp [indicator, h]
    rw [this, integral_indicator measurableSet_Ico, integral_const_mul,
      setIntegral_congr_set (Ico_ae_eq_Icc (μ := D.law)), H.hMB, mul_zero]
  have hS2 : S2_3 D α s m r (Qc4 D n k η b s t) (Uc4 D n k η b s r) = 0 := by
    unfold S2_3
    apply integral_eq_zero_of_ae
    filter_upwards [ae_ne (D := D) r] with θ hθr
    simp only [Pi.zero_apply]
    by_cases h1 : θ < s
    · simp [Qc4, Uc4, h1]
    · by_cases h2 : θ < t
      · simp [Qc4, Uc4, h1, h2, h2.le.trans H.htr]
      · by_cases h3 : θ < r
        · push Not at h1 h2
          have htr' : t < r := lt_of_le_of_lt h2 h3
          have hm := hmt' htr'
          have : Mw3 α s m r θ = α * θ := by
            simp only [Mw3, not_lt.2 h1, h3, if_false, if_true]
            exact max_eq_right (le_trans hm (mul_le_mul_of_nonneg_left h2 hα.le))
          rw [this]; ring
        · have h4 : r < θ := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm hθr)
          simp [Qc4, Uc4, h1, h2, not_le.2 h4]
  have hS3 : S3_3 D α η s m r (Uc4 D n k η b s r) = 0 := by
    unfold S3_3
    apply integral_eq_zero_of_ae
    filter_upwards with θ
    simp only [Pi.zero_apply]
    by_cases h1 : θ < s
    · rw [cw3_of_lt h1, mul_zero]
    · push Not at h1
      by_cases h2 : θ < r
      · have hc : clampS s D.hi θ = θ := clampS_of_mem ⟨h1, h2.le.trans H.hrh⟩
        have : Gw η s D.hi (Uc4 D n k η b s r) θ = 0 := by
          simp only [Gw, hc, Uc4, not_lt.2 h1, lt_irrefl, if_false, h2.le,
            H.hst.trans H.htr, if_true]
          ring
        rw [this, zero_mul]
      · rw [cw3_of_ge_r (not_lt.1 h2) h1, mul_zero]
  rw [hS1, hS2, hS3]; ring

end Cand4

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

/-- From the parameters of a three-cutoff certificate to the four-region structure of every
optimal contest. -/
lemma t4_structure {n k : ℕ} {η α b s t r m c0 c1 θc κ : ℝ}
    (H : CandHyp4 D n k η b s t r) (hα0 : 0 < α) (hα1 : α < 1)
    (hC : ∫ θ, cw3 α s m r θ ∂D.law = 0) (hJ : α * s + (1 - α) ≤ m)
    (hJr : m ≤ α * r + (1 - α)) (hm : 0 < m)
    (hmt : α * t ≤ m) (hmt' : t < r → m ≤ α * t)
    (hsc0 : s ≤ c0) (hc0 : c0 < θc) (hθc1 : θc < c1) (hc1t : c1 ≤ t) (hκη : κ < η)
    (hderL : ∀ θ ∈ Ioo D.lo c0, ∃ d, d < η ∧ HasDerivAt (QE D n k) d θ)
    (hderR : ∀ θ ∈ Ioo c1 D.hi, ∃ d, d < η ∧ HasDerivAt (QE D n k) d θ)
    (hlipW : ∀ x y, c1 ≤ x → x ≤ y → y ≤ D.hi → QE D n k y - QE D n k x ≤ κ * (y - x))
    (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    ∃ θ1 θ2 θ3 : ℝ, D.lo ≤ θ1 ∧ θ1 < θc ∧ θc < θ2 ∧ θ2 ≤ θ3 ∧ θ3 ≤ D.hi ∧
      NoTension D η n k Q U D.lo θ1 ∧ NoTension D η n k Q U θ3 D.hi ∧
      NoEffort D η n k Q U θ1 θ2 ∧ Efficient D η n k Q U θ2 θ3 := by
  have hsI : s ∈ Icc D.lo D.hi := ⟨H.hs, (H.hst.trans H.htr).trans H.hrh⟩
  have hsr : s ≤ r := H.hst.trans H.htr
  have hobjc := c4_obj H hα0 hα1 hC hmt hmt'
  have hle : Kc3 D α η s m r n k ≤ obj D α Q U := hobjc ▸ hopt.2 _ _ (c4_adm H)
  obtain ⟨F1, F2, F2r, F3, F4⟩ := cert_eq3 hα0 hα1 hsI hsr H.hrh hJ hJr hm hC hopt.1 hle
  obtain ⟨hQr, hmono, hcif, hIC⟩ := hopt.1
  have hUc := IC_continuousOn hIC
  have hUmono : MonotoneOn U (Icc D.lo D.hi) := fun x hx y hy hxy => by
    have := (hIC.1 x hx y hy hxy).1; linarith
  have hQi := Q_integrable hmono hQr
  have hEc : Continuous (QE D n k) := QE_continuous n k
  have hEi := integrable_of_contOn (D := D) hEc.continuousOn
  have hlot : D.lo ≤ t := H.hs.trans H.hst
  have hth : t ≤ D.hi := H.htr.trans H.hrh
  have hlor : D.lo ≤ r := H.hs.trans hsr
  have F2' : ∀ x ∈ Icc t D.hi, Dfun D n k Q x = 0 := by
    intro x hx
    by_cases hxr : r ≤ x
    · exact F2r x ⟨hxr, hx.2⟩
    · push Not at hxr
      exact F2 x ⟨hlot.trans hx.1, hx.2⟩ (H.hst.trans hx.1)
        ((hmt' (lt_of_le_of_lt hx.1 hxr)).trans (mul_le_mul_of_nonneg_left hx.1 hα0.le)) hxr.le
  have D1 : ∀ θ ∈ Ioo D.lo s, Q θ = QE D n k θ :=
    dfun_zero_to_eq hmono hQr le_rfl hsI.2 F1
  have D2 : ∀ θ ∈ Ioo t D.hi, Q θ = QE D n k θ :=
    dfun_zero_to_eq hmono hQr hlot le_rfl F2'
  have D3 : ∀ θ ∈ Ioo D.lo t, Q θ = U θ := by
    apply ae_eq_to_eq hmono hUc le_rfl hth
    filter_upwards [F3] with θ hθ hθI
    apply hθ ⟨hθI.1.le, hθI.2.le.trans hth⟩
    by_cases h : θ < s
    · exact Or.inl h
    · right; left
      exact ⟨lt_of_lt_of_le hθI.2 H.htr,
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hθI.2 hα0) hmt⟩
  have D3' : ∀ θ ∈ Ioo r D.hi, Q θ = U θ := by
    apply ae_eq_to_eq hmono hUc hlor le_rfl
    filter_upwards [F3] with θ hθ hθI
    exact hθ ⟨hlor.trans hθI.1.le, hθI.2.le⟩ (Or.inr (Or.inr hθI.1.le))
  have D4 : ∀ θ ∈ Ioo D.lo s, U θ = QE D n k θ := fun θ hθ =>
    (D3 θ ⟨hθ.1, hθ.2.trans_le H.hst⟩).symm.trans (D1 θ hθ)
  have D5 : ∀ θ ∈ Ioo r D.hi, U θ = QE D n k θ := fun θ hθ =>
    (D3' θ hθ).symm.trans (D2 θ ⟨lt_of_le_of_lt H.htr hθ.1, hθ.2⟩)
  -- derivative of U on (s, r)
  have hUder : ∀ θ ∈ Ioo s r, HasDerivWithinAt U η (Ici θ) θ := by
    intro θ hθ
    have hline : HasDerivWithinAt (fun y => U s + η * (y - s)) η (Ici θ) θ := by
      have := ((hasDerivAt_id θ).sub_const s).const_mul η
      simpa using (this.const_add (U s)).hasDerivWithinAt
    apply hline.congr_of_eventuallyEq
    · filter_upwards [inter_mem_nhdsWithin (Ici θ) (Iio_mem_nhds hθ.2), self_mem_nhdsWithin]
        with y hy hy'
      exact F4 y ⟨hθ.1.le.trans hy'.out, hy.2.out.le⟩
    · exact F4 θ ⟨hθ.1.le, hθ.2.le⟩
  -- U(r) ≤ Q_E(r)
  have hUr : U r ≤ QE D n k r := by
    rcases eq_or_lt_of_le H.hrh with hrh | hrh
    · rw [hrh, QE_hi H.hk]
      have := hIC.2.1 D.hi ⟨D.lo_lt_hi.le, le_rfl⟩
      have := (hQr D.hi ⟨D.lo_lt_hi.le, le_rfl⟩).2
      linarith
    · have hEq : EqOn U (QE D n k) (Icc r D.hi) :=
        EqOn.of_subset_closure (fun θ hθ => D5 θ hθ) (hUc.mono (Icc_subset_Icc hlor le_rfl))
          hEc.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo hrh.ne])
      exact (hEq ⟨le_rfl, hrh.le⟩).le
  refine ⟨s, t, r, H.hs, lt_of_le_of_lt hsc0 hc0, lt_of_lt_of_le hθc1 hc1t, H.htr, H.hrh,
    ?_, ?_, ?_, ?_⟩
  · -- no tension on (θ̲, s)
    intro θ hθ
    refine ⟨D3 θ ⟨hθ.1, hθ.2.trans_le H.hst⟩, D4 θ hθ, ?_⟩
    obtain ⟨d, hd, hderiv⟩ := hderL θ ⟨hθ.1, hθ.2.trans_le hsc0⟩
    refine ⟨d, hd, (hderiv.hasDerivWithinAt).congr_of_eventuallyEq ?_ (D4 θ hθ)⟩
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hθ.1 hθ.2)] with y hy
    exact D4 y hy
  · -- no tension on (r, θ̄)
    intro θ hθ
    refine ⟨D3' θ hθ, D5 θ hθ, ?_⟩
    obtain ⟨d, hd, hderiv⟩ := hderR θ ⟨lt_of_le_of_lt (hc1t.trans H.htr) hθ.1, hθ.2⟩
    refine ⟨d, hd, (hderiv.hasDerivWithinAt).congr_of_eventuallyEq ?_ (D5 θ hθ)⟩
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hθ.1 hθ.2)] with y hy
    exact D5 y hy
  · -- no effort on (s, t)
    refine ⟨fun θ hθ => ⟨D3 θ ⟨H.hs.trans_lt hθ.1, hθ.2⟩,
      hUder θ ⟨hθ.1, lt_of_lt_of_le hθ.2 H.htr⟩⟩, ?_⟩
    have hDs : Dfun D n k Q s = 0 := F1 s ⟨H.hs, le_rfl⟩
    have hDt : Dfun D n k Q t = 0 := F2' t ⟨le_rfl, hth⟩
    have hgi : Integrable (fun θ => QE D n k θ - Q θ) D.law := hEi.sub hQi
    have hIco : ∫ θ in Ico s t, (QE D n k θ - Q θ) ∂D.law = 0 := by
      rw [← tail_sub hgi H.hst]; unfold Dfun at hDs hDt; rw [hDs, hDt, sub_zero]
    rw [setIntegral_congr_set (Ioo_ae_eq_Ico (μ := D.law)),
      setIntegral_congr_set (Ioo_ae_eq_Ico (μ := D.law)) (f := QE D n k)]
    rw [integral_sub hEi.integrableOn hQi.integrableOn] at hIco
    linarith
  · -- efficient on (t, r)
    intro θ hθ
    have hθI : θ ∈ Ioo t D.hi := ⟨hθ.1, hθ.2.trans_le H.hrh⟩
    refine ⟨D2 θ hθI, ?_, hUder θ ⟨H.hst.trans_lt hθ.1, hθ.2⟩⟩
    have h1 : U θ = U s + η * (θ - s) := F4 θ ⟨H.hst.trans hθ.1.le, hθ.2.le⟩
    have h2 : U r = U s + η * (r - s) := F4 r ⟨hsr, le_rfl⟩
    have h3 := hlipW θ r (hc1t.trans hθ.1.le) hθ.2.le H.hrh
    have h4 : 0 < r - θ := by linarith [hθ.2]
    nlinarith

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma clampS_lip {a c : ℝ} (hac : a ≤ c) {x y : ℝ} (hxy : x ≤ y) :
    clampS a c y - clampS a c x ≤ y - x := by
  have e1 : max y a - max x a ≤ y - x := by
    simp only [max_def]; split_ifs <;> linarith
  have e0 : max x a ≤ max y a := max_le_max_right a hxy
  have e2 : min (max y a) c - min (max x a) c ≤ max y a - max x a := by
    simp only [min_def]; split_ifs <;> linarith
  unfold clampS; linarith

/-- clamped root function: `φ(b, x) = E(clamp x) − η (x − b)` -/
noncomputable def phiC (D : ValueDist) (n k : ℕ) (η a c b x : ℝ) : ℝ :=
  QE D n k (clampS a c x) - η * (x - b)

lemma phiC_cont (n k : ℕ) (η a c : ℝ) :
    Continuous (fun p : ℝ × ℝ => phiC D n k η a c p.1 p.2) := by
  unfold phiC
  have := QE_continuous (D := D) n k
  have := clampS_cont a c
  fun_prop

lemma phiC_anti {n k : ℕ} {η κ a c : ℝ} (hac : a ≤ c) (hκ : 0 ≤ κ) (hκη : κ < η)
    (hlip : ∀ x y, a ≤ x → x ≤ y → y ≤ c → QE D n k y - QE D n k x ≤ κ * (y - x))
    (b : ℝ) : StrictAnti (phiC D n k η a c b) := by
  intro x y hxy
  unfold phiC
  have h1 := clampS_mem (θ := x) hac
  have h2 := clampS_mem (θ := y) hac
  have h3 := clampS_mono a c hxy.le
  have h4 := hlip _ _ h1.1 h3 h2.2
  have h5 := clampS_lip hac hxy.le
  have h6 : κ * (clampS a c y - clampS a c x) ≤ κ * (y - x) := mul_le_mul_of_nonneg_left h5 hκ
  nlinarith

lemma phiC_root_exists {n k : ℕ} {η a c : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (b : ℝ) :
    ∃ x, phiC D n k η a c b x = 0 := by
  have hcont : ContinuousOn (phiC D n k η a c b) (Icc b (b + 2 / η)) :=
    ((phiC_cont (D := D) n k η a c).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hab : b ≤ b + 2 / η := by have := div_pos two_pos hη; linarith
  have hL : 0 ≤ phiC D n k η a c b b := by
    unfold phiC; simp only [sub_self, mul_zero, sub_zero]; exact QE_nonneg n k _
  have hR : phiC D n k η a c b (b + 2 / η) ≤ 0 := by
    unfold phiC
    have := QE_le_one' (D := D) hk hkn (clampS a c (b + 2 / η))
    have : η * (b + 2 / η - b) = 2 := by field_simp; ring
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hab hcont ⟨hR, hL⟩
  exact ⟨x, hx⟩

noncomputable def xroot (D : ValueDist) (n k : ℕ) (η a c b : ℝ) : ℝ :=
  Classical.epsilon (fun x => phiC D n k η a c b x = 0)

lemma xroot_spec {n k : ℕ} {η a c : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (b : ℝ) :
    phiC D n k η a c b (xroot D n k η a c b) = 0 :=
  Classical.epsilon_spec (phiC_root_exists hk hkn hη b)

lemma xroot_cont {n k : ℕ} {η κ a c : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (hac : a ≤ c)
    (hκ : 0 ≤ κ) (hκη : κ < η)
    (hlip : ∀ x y, a ≤ x → x ≤ y → y ≤ c → QE D n k y - QE D n k x ≤ κ * (y - x))
    (b1 b2 : ℝ) : ContinuousOn (xroot D n k η a c) (Icc b1 b2) :=
  implicit_cont (φ := fun b x => phiC D n k η a c b x)
    (fun _ _ y => (phiC_cont (D := D) n k η a c).continuousAt)
    (fun b _ => phiC_anti hac hκ hκη hlip b) (fun b _ => xroot_spec hk hkn hη b)

lemma xroot_ge {n k : ℕ} {η κ a c : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (hac : a ≤ c)
    (hκ : 0 ≤ κ) (hκη : κ < η)
    (hlip : ∀ x y, a ≤ x → x ≤ y → y ≤ c → QE D n k y - QE D n k x ≤ κ * (y - x))
    (b x : ℝ) (hx : 0 ≤ phiC D n k η a c b x) : x ≤ xroot D n k η a c b := by
  by_contra h; push Not at h
  have := phiC_anti hac hκ hκη hlip b h
  rw [xroot_spec hk hkn hη b] at this
  linarith

lemma xroot_le {n k : ℕ} {η κ a c : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (hac : a ≤ c)
    (hκ : 0 ≤ κ) (hκη : κ < η)
    (hlip : ∀ x y, a ≤ x → x ≤ y → y ≤ c → QE D n k y - QE D n k x ≤ κ * (y - x))
    (b x : ℝ) (hx : phiC D n k η a c b x ≤ 0) : xroot D n k η a c b ≤ x := by
  by_contra h; push Not at h
  have := phiC_anti hac hκ hκη hlip b h
  rw [xroot_spec hk hkn hη b] at this
  linarith

lemma xroot_mono {n k : ℕ} {η κ a c : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (hac : a ≤ c)
    (hκ : 0 ≤ κ) (hκη : κ < η)
    (hlip : ∀ x y, a ≤ x → x ≤ y → y ≤ c → QE D n k y - QE D n k x ≤ κ * (y - x)) :
    Monotone (xroot D n k η a c) := by
  intro b1 b2 hb
  apply xroot_ge hk hkn hη hac hκ hκη hlip
  have := xroot_spec (D := D) (a := a) (c := c) hk hkn hη b1
  unfold phiC at this ⊢
  nlinarith

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma Psi3_continuousAt {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (p0 : ℝ × ℝ × ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => ∫ θ, cw3 α p.1 p.2.1 p.2.2 θ ∂D.law) p0 := by
  apply continuousAt_of_dominated (bound := fun _ => 2 * (|p0.2.1| + 1 + α * D.hi + 1))
  · exact Eventually.of_forall fun p => (cw3_measurable α p.1 p.2.1 p.2.2).aestronglyMeasurable
  · have : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 p0, |p.2.1| < |p0.2.1| + 1 := by
      have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ => |p.2.1|) p0 := by fun_prop
      exact hc.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with p hp
    filter_upwards [ae_mem D] with θ hθ
    rw [Real.norm_eq_abs]
    have := cw3_bdd (D := D) (s := p.1) (m := p.2.1) (r := p.2.2) hα hα1 θ hθ
    linarith
  · exact integrable_const _
  · filter_upwards [ae_ne (D := D) p0.1, ae_ne (D := D) p0.2.2] with θ h1 h2
    have hc1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1) p0 := by fun_prop
    have hc2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) p0 := by fun_prop
    rcases lt_or_gt_of_ne h1 with h | h
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hc1.eventually (lt_mem_nhds h)] with p hp
      exact (cw3_of_lt hp).symm
    · rcases lt_or_gt_of_ne h2 with h' | h'
      · have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ => (1 - α) - max (p.2.1 - α * θ) 0) p0 := by
          fun_prop
        refine hc.congr ?_
        filter_upwards [hc1.eventually (gt_mem_nhds h), hc2.eventually (lt_mem_nhds h')]
          with p hp hp'
        exact (cw3_mid hp.le hp').symm
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hc1.eventually (gt_mem_nhds h), hc2.eventually (gt_mem_nhds h')]
          with p hp hp'
        exact (cw3_of_ge_r hp'.le hp.le).symm

/-- the FOC function, made strictly antitone in `m` -/
noncomputable def F3 (D : ValueDist) (α s r m : ℝ) : ℝ :=
  ∫ θ, cw3 α s m r θ ∂D.law - min (m - α * s) 0

lemma F3_continuousAt {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (p0 : ℝ × ℝ × ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => F3 D α p.1 p.2.2 p.2.1) p0 := by
  unfold F3
  exact (Psi3_continuousAt hα hα1 p0).sub (by fun_prop)

lemma law_Ico_real_pos {s r : ℝ} (hs : D.lo ≤ s) (hsr : s < r) (hr : r ≤ D.hi) :
    0 < D.law.real (Ico s r) := by
  rw [Measure.real]
  exact ENNReal.toReal_pos (law_Ico_pos (D := D) hs hsr hr).ne' (measure_ne_top _ _)

lemma cw3_eq_ind (α s m r : ℝ) (hsr : s ≤ r) : cw3 α s m r =
    (Ico s r).indicator (fun θ => (1 - α) - max (m - α * θ) 0) := by
  funext θ
  by_cases h1 : θ < s
  · rw [cw3_of_lt h1, indicator_of_notMem (fun h => absurd h.1 (not_le.2 h1))]
  · push Not at h1
    by_cases h2 : θ < r
    · rw [cw3_mid h1 h2, indicator_of_mem (show θ ∈ Ico s r from ⟨h1, h2⟩)]
    · push Not at h2
      rw [cw3_of_ge_r h2 h1, indicator_of_notMem (fun h => absurd h.2 (not_lt.2 h2))]

lemma F3_anti {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {s r : ℝ} (hs : D.lo ≤ s) (hsr : s < r)
    (hr : r ≤ D.hi) : StrictAnti (fun m => F3 D α s r m) := by
  intro m1 m2 h12
  have hci : ∀ m, Integrable (cw3 α s m r) D.law := fun m => cw3_integrable hα hα1
  have hle : ∀ θ, cw3 α s m2 r θ ≤ cw3 α s m1 r θ := by
    intro θ
    rw [cw3_eq_ind α s m1 r hsr.le, cw3_eq_ind α s m2 r hsr.le]
    by_cases h : θ ∈ Ico s r
    · rw [indicator_of_mem h, indicator_of_mem h]
      linarith [max_le_max (show m1 - α * θ ≤ m2 - α * θ by linarith) (le_refl (0:ℝ))]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hI : ∫ θ, cw3 α s m2 r θ ∂D.law ≤ ∫ θ, cw3 α s m1 r θ ∂D.law :=
    integral_mono (hci m2) (hci m1) hle
  unfold F3
  by_cases hm1 : m1 < α * s
  · have : min (m1 - α * s) 0 < min (m2 - α * s) 0 := by
      rw [min_eq_left (by linarith : m1 - α * s ≤ 0)]
      exact lt_min (by linarith) (by linarith)
    linarith
  · push Not at hm1
    have hmin1 : min (m1 - α * s) 0 = 0 := min_eq_right (by linarith)
    have hmin2 : min (m2 - α * s) 0 = 0 := min_eq_right (by linarith)
    show ∫ θ, cw3 α s m2 r θ ∂D.law - min (m2 - α * s) 0 <
      ∫ θ, cw3 α s m1 r θ ∂D.law - min (m1 - α * s) 0
    rw [hmin1, hmin2]
    set h : ℝ → ℝ := fun θ => max (m2 - α * θ) 0 - max (m1 - α * θ) 0
    have hhc : Continuous h := by simp only [h]; fun_prop
    -- on [s, s'] with s' close to s the difference is positive
    set s' := (s + r) / 2
    have hss' : s < s' := by simp only [s']; linarith
    have hs'r : s' < r := by simp only [s']; linarith
    have hpos : 0 < ∫ θ in Icc s s', h θ ∂D.law := by
      apply setIntegral_Icc_pos_of_cont hs hss' (hs'r.le.trans hr) hhc
      · intro θ _
        simp only [h]
        linarith [max_le_max (show m1 - α * θ ≤ m2 - α * θ by linarith) (le_refl (0:ℝ))]
      · exact ⟨le_rfl, hss'.le⟩
      · simp only [h]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        linarith
    have hdiff : ∀ θ ∈ Icc s s', cw3 α s m1 r θ - cw3 α s m2 r θ = h θ := by
      intro θ hθ
      rw [cw3_mid hθ.1 (hθ.2.trans_lt hs'r), cw3_mid hθ.1 (hθ.2.trans_lt hs'r)]
      simp only [h]; ring
    have h2 : ∫ θ in Icc s s', h θ ∂D.law ≤
        ∫ θ, (cw3 α s m1 r θ - cw3 α s m2 r θ) ∂D.law := by
      rw [setIntegral_congr_fun measurableSet_Icc (fun θ hθ => (hdiff θ hθ).symm)]
      exact setIntegral_le_integral ((hci m1).sub (hci m2))
        (Eventually.of_forall fun θ => by simp only [Pi.zero_apply]; linarith [hle θ])
    rw [integral_sub (hci m1) (hci m2)] at h2
    linarith

lemma F3_low {α s r : ℝ} (hα : 0 < α) (hsr : s ≤ r) :
    F3 D α s r (α * s) = (1 - α) * D.law.real (Ico s r) := by
  unfold F3
  rw [cw3_eq_ind α s (α * s) r hsr, integral_indicator measurableSet_Ico, sub_self, min_self,
    sub_zero]
  rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => 1 - α) (fun θ hθ => by
    have : α * s ≤ α * θ := mul_le_mul_of_nonneg_left hθ.1 hα.le
    simp only; rw [max_eq_right (by linarith)]; ring)]
  rw [setIntegral_const, smul_eq_mul]; ring

lemma F3_root {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {s r : ℝ} (hs : D.lo ≤ s) (hsr : s < r)
    (hr : r ≤ D.hi) : ∃ m, F3 D α s r m = 0 := by
  have hcont : ContinuousOn (fun m => F3 D α s r m) (Icc (α * s) (α * D.hi + 1)) := by
    intro m _
    have h1 := F3_continuousAt (D := D) hα hα1 (s, m, r)
    have h2 : ContinuousAt (fun m : ℝ => ((s, m, r) : ℝ × ℝ × ℝ)) m := by fun_prop
    exact (ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => F3 D α p.1 p.2.2 p.2.1)
      (f := fun m : ℝ => ((s, m, r) : ℝ × ℝ × ℝ)) (x := m) h1 h2).continuousWithinAt
  have hsh : s ≤ D.hi := hsr.le.trans hr
  have hab : α * s ≤ α * D.hi + 1 := by nlinarith
  have hpos := law_Ico_real_pos (D := D) hs hsr hr
  have hL : 0 < F3 D α s r (α * s) := by
    rw [F3_low hα hsr.le]; exact mul_pos (by linarith) hpos
  have hR : F3 D α s r (α * D.hi + 1) < 0 := by
    unfold F3
    rw [min_eq_right (by nlinarith), sub_zero, cw3_eq_ind α s _ r hsr.le,
      integral_indicator measurableSet_Ico]
    have hle : ∫ θ in Ico s r, ((1 - α) - max (α * D.hi + 1 - α * θ) 0) ∂D.law ≤
        ∫ θ in Ico s r, (-α) ∂D.law := by
      apply setIntegral_mono_on _ (integrableOn_const (by simp)) measurableSet_Ico
      · intro θ hθ
        have : α * θ ≤ α * D.hi := mul_le_mul_of_nonneg_left (hθ.2.le.trans hr) hα.le
        rw [max_eq_left (by linarith)]; linarith
      · exact (integrable_of_contOn (D := D) (by fun_prop)).integrableOn
    rw [setIntegral_const, smul_eq_mul] at hle
    nlinarith
  obtain ⟨m, _, hm⟩ := intermediate_value_Icc' hab hcont ⟨hR.le, hL.le⟩
  exact ⟨m, hm⟩

lemma F3_root_props {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {s r m : ℝ} (hs : D.lo ≤ s)
    (hsr : s < r) (hr : r ≤ D.hi) (hm : F3 D α s r m = 0) :
    ∫ θ, cw3 α s m r θ ∂D.law = 0 ∧ α * s + (1 - α) ≤ m ∧ m ≤ α * r + (1 - α) := by
  have hpos := law_Ico_real_pos (D := D) hs hsr hr
  have hms : α * s ≤ m := by
    by_contra h; push Not at h
    have hanti := F3_anti (D := D) hα hα1 hs hsr hr h
    simp only at hanti
    rw [hm, F3_low hα hsr.le] at hanti
    have : 0 < (1 - α) * D.law.real (Ico s r) := mul_pos (by linarith) hpos
    linarith
  have hC : ∫ θ, cw3 α s m r θ ∂D.law = 0 := by
    unfold F3 at hm; rw [min_eq_right (by linarith)] at hm; linarith
  refine ⟨hC, ?_, ?_⟩
  · by_contra h; push Not at h
    have hge : ∫ θ in Ico s r, ((1 - α) - (m - α * s)) ∂D.law ≤
        ∫ θ in Ico s r, ((1 - α) - max (m - α * θ) 0) ∂D.law := by
      apply setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_of_contOn (D := D) (by fun_prop)).integrableOn measurableSet_Ico
      intro θ hθ
      have : α * s ≤ α * θ := mul_le_mul_of_nonneg_left hθ.1 hα.le
      have : max (m - α * θ) 0 ≤ m - α * s := max_le (by linarith) (by linarith)
      linarith
    rw [cw3_eq_ind α s m r hsr.le, integral_indicator measurableSet_Ico] at hC
    rw [hC, setIntegral_const, smul_eq_mul] at hge
    nlinarith
  · by_contra h; push Not at h
    have hle : ∫ θ in Ico s r, ((1 - α) - max (m - α * θ) 0) ∂D.law ≤
        ∫ θ in Ico s r, ((1 - α) - (m - α * r)) ∂D.law := by
      apply setIntegral_mono_on (integrable_of_contOn (D := D) (by fun_prop)).integrableOn
        (integrableOn_const (by simp)) measurableSet_Ico
      intro θ hθ
      have : α * θ ≤ α * r := mul_le_mul_of_nonneg_left hθ.2.le hα.le
      have : m - α * r ≤ max (m - α * θ) 0 := le_trans (by linarith) (le_max_left _ _)
      linarith
    rw [cw3_eq_ind α s m r hsr.le, integral_indicator measurableSet_Ico] at hC
    rw [hC, setIntegral_const, smul_eq_mul] at hle
    nlinarith

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma iic_sub {g : ℝ → ℝ} (hg : Integrable g D.law) {x y : ℝ} (hxy : x ≤ y) :
    ∫ θ in Iic y, g θ ∂D.law - ∫ θ in Iic x, g θ ∂D.law = ∫ θ in Icc x y, g θ ∂D.law := by
  have hU : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic hxy).symm
  have := setIntegral_union (μ := D.law) (f := g) (s := Iic x) (t := Ioc x y)
    (Set.disjoint_left.2 fun z hz hz' => absurd hz'.1 (not_lt.2 hz.out)) measurableSet_Ioc
    hg.integrableOn hg.integrableOn
  rw [← hU] at this
  rw [this, setIntegral_congr_set (Ioc_ae_eq_Icc (μ := D.law))]
  ring

lemma law_real_Icc {x y : ℝ} (hxy : x ≤ y) : D.law.real (Icc x y) = D.cdf y - D.cdf x := by
  have := iic_sub (D := D) (g := fun _ => (1 : ℝ)) (integrable_const 1) hxy
  rw [← cdf_eq_setIntegral, ← cdf_eq_setIntegral, setIntegral_const, smul_eq_mul, mul_one] at this
  exact this.symm

lemma law_real_Ioc {x y : ℝ} (hxy : x ≤ y) : D.law.real (Ioc x y) = D.cdf y - D.cdf x := by
  rw [Measure.real, measure_congr (Ioc_ae_eq_Icc (μ := D.law)), ← Measure.real, law_real_Icc hxy]

lemma law_real_Ico {x y : ℝ} (hxy : x ≤ y) : D.law.real (Ico x y) = D.cdf y - D.cdf x := by
  rw [Measure.real, measure_congr (Ico_ae_eq_Icc (μ := D.law)), ← Measure.real, law_real_Icc hxy]

/-- the primitive `A(x) = ∫_{θ ≤ x} (Q_E θ − η θ) dF` -/
noncomputable def Aprim (D : ValueDist) (n k : ℕ) (η x : ℝ) : ℝ :=
  ∫ θ in Iic x, (QE D n k θ - η * θ) ∂D.law

lemma Aprim_cont (n k : ℕ) (η : ℝ) : Continuous (Aprim D n k η) :=
  primitive_continuous (integrable_of_contOn (D := D)
    ((QE_continuous n k).sub (by fun_prop : Continuous fun θ : ℝ => η * θ)).continuousOn)

lemma G_eq_prim {n k : ℕ} {η b s x : ℝ} (hsx : s ≤ x) :
    ∫ θ in Icc s x, (QE D n k θ - η * (θ - b)) ∂D.law =
      (Aprim D n k η x + η * b * D.cdf x) - (Aprim D n k η s + η * b * D.cdf s) := by
  have hint : Integrable (fun θ => QE D n k θ - η * (θ - b)) D.law :=
    integrable_of_contOn ((QE_continuous n k).sub (by fun_prop : Continuous fun θ : ℝ => η * (θ - b))).continuousOn
  rw [← iic_sub hint hsx]
  have h : ∀ z, ∫ θ in Iic z, (QE D n k θ - η * (θ - b)) ∂D.law =
      Aprim D n k η z + η * b * D.cdf z := by
    intro z
    have e : (fun θ => QE D n k θ - η * (θ - b)) = fun θ => (QE D n k θ - η * θ) + η * b := by
      funext θ; ring
    have hA : Integrable (fun θ => QE D n k θ - η * θ) D.law := integrable_of_contOn (D := D)
      ((QE_continuous n k).sub (by fun_prop : Continuous fun θ : ℝ => η * θ)).continuousOn
    rw [e, integral_add (f := fun θ => QE D n k θ - η * θ) (g := fun _ => η * b) hA.integrableOn
      (integrable_const _).integrableOn, setIntegral_const, smul_eq_mul, cdf_eq_setIntegral,
      setIntegral_const, smul_eq_mul, mul_one]
    unfold Aprim; ring
  rw [h, h]

/-- integral bounds over intervals through the density bounds -/
lemma setIntegral_Icc_le_const {g : ℝ → ℝ} {c x y : ℝ} (hxy : x ≤ y)
    (hg : IntegrableOn g (Icc x y) D.law) (hgc : ∀ θ ∈ Icc x y, g θ ≤ c) :
    ∫ θ in Icc x y, g θ ∂D.law ≤ c * (D.cdf y - D.cdf x) := by
  have := setIntegral_mono_on hg (integrableOn_const (by simp)) measurableSet_Icc hgc
  rw [setIntegral_const, smul_eq_mul, law_real_Icc hxy] at this
  linarith

lemma setIntegral_Icc_ge_const {g : ℝ → ℝ} {c x y : ℝ} (hxy : x ≤ y)
    (hg : IntegrableOn g (Icc x y) D.law) (hgc : ∀ θ ∈ Icc x y, c ≤ g θ) :
    c * (D.cdf y - D.cdf x) ≤ ∫ θ in Icc x y, g θ ∂D.law := by
  have := setIntegral_mono_on (integrableOn_const (by simp)) hg measurableSet_Icc hgc
  rw [setIntegral_const, smul_eq_mul, law_real_Icc hxy] at this
  linarith

lemma Icc_split {g : ℝ → ℝ} (hg : Integrable g D.law) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    ∫ θ in Icc x z, g θ ∂D.law = ∫ θ in Icc x y, g θ ∂D.law + ∫ θ in Icc y z, g θ ∂D.law := by
  have h1 := iic_sub hg hxy
  have h2 := iic_sub hg hyz
  have h3 := iic_sub hg (hxy.trans hyz)
  linarith

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

structure ExHyp (D : ValueDist) (n k : ℕ) (η α β B κ ε1 c0 c1 d0 bM w : ℝ) : Prop where
  hk : 1 ≤ k
  hkn : k < n
  hη : 0 < η
  hα0 : 0 < α
  hα1 : α < 1
  hβ : 0 < β
  hfβ : ∀ θ ∈ Icc D.lo D.hi, β ≤ D.f θ
  hfB : ∀ θ ∈ Icc D.lo D.hi, D.f θ ≤ B
  hκ : 0 ≤ κ
  hκη : κ < η
  hc01 : c0 < c1
  hw : 0 < w
  hxh : c1 + w < D.hi
  hd0 : 0 < d0
  hlod : D.lo ≤ c0 - d0
  hlipL : ∀ x y, D.lo ≤ x → x ≤ y → y ≤ c0 → QE D n k y - QE D n k x ≤ κ * (y - x)
  hlipR : ∀ x y, c1 ≤ x → x ≤ y → y ≤ D.hi → QE D n k y - QE D n k x ≤ κ * (y - x)
  hE0 : QE D n k c0 ≤ ε1
  hE1 : 1 - ε1 ≤ QE D n k c1
  hε1 : 0 ≤ ε1
  e5 : bM + ε1 / η ≤ c0 - d0
  e6a : ε1 ≤ η * d0 / 4
  e6b : B * (c1 - c0) < β * η * d0 ^ 2 / 8
  e7 : c1 - (1 - ε1) / η ≤ bM
  e8 : η * (c1 + w - bM) ≤ 1 / 2 - ε1
  e9 : B * η * (c1 - bM) ^ 2 < β * w / 2
  e10 : α * B * (c1 + w - bM) ^ 2 < (1 - α) * β * min (D.hi - (c1 + w)) (1 / (2 * η))

lemma xroot_continuous {n k : ℕ} {η κ a c : ℝ} (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hac : a ≤ c) (hκ : 0 ≤ κ) (hκη : κ < η)
    (hlip : ∀ x y, a ≤ x → x ≤ y → y ≤ c → QE D n k y - QE D n k x ≤ κ * (y - x)) :
    Continuous (xroot D n k η a c) := by
  rw [continuous_iff_continuousAt]
  intro b
  exact (xroot_cont hk hkn hη hac hκ hκη hlip (b - 1) (b + 1)).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

noncomputable def sBf (D : ValueDist) (n k : ℕ) (η c0 b : ℝ) : ℝ := max D.lo (xroot D n k η D.lo c0 b)
noncomputable def rBf (D : ValueDist) (n k : ℕ) (η c1 b : ℝ) : ℝ := min D.hi (xroot D n k η c1 D.hi b)
noncomputable def bmf (D : ValueDist) (n k : ℕ) (η c1 : ℝ) : ℝ := c1 - QE D n k c1 / η

section Ex
variable {n k : ℕ} {η α β B κ ε1 c0 c1 d0 bM w : ℝ} (H : ExHyp D n k η α β B κ ε1 c0 c1 d0 bM w)
include H

lemma ex_B0 : 0 ≤ B := by
  have := H.hfβ D.lo ⟨le_rfl, D.lo_lt_hi.le⟩
  have := H.hfB D.lo ⟨le_rfl, D.lo_lt_hi.le⟩
  linarith [H.hβ]

lemma ex_lo0 : D.lo < c0 := by linarith [H.hlod, H.hd0]
lemma ex_c1h : c1 < D.hi := by linarith [H.hxh, H.hw]

lemma ex_bmM : bmf D n k η c1 ≤ bM := by
  have := H.e7
  have : (1 - ε1) / η ≤ QE D n k c1 / η := div_le_div_of_nonneg_right H.hE1 H.hη.le
  unfold bmf; linarith

lemma ex_xs_ge (b : ℝ) : b ≤ xroot D n k η D.lo c0 b := by
  apply xroot_ge H.hk H.hkn H.hη (ex_lo0 H).le H.hκ H.hκη H.hlipL
  unfold phiC; simp only [sub_self, mul_zero, sub_zero]; exact QE_nonneg n k _

lemma ex_xs_le (b : ℝ) : xroot D n k η D.lo c0 b ≤ b + ε1 / η := by
  apply xroot_le H.hk H.hkn H.hη (ex_lo0 H).le H.hκ H.hκη H.hlipL
  unfold phiC
  have h1 : QE D n k (clampS D.lo c0 (b + ε1 / η)) ≤ QE D n k c0 :=
    QE_mono H.hk H.hkn (clampS_mem (ex_lo0 H).le).2
  have hη0 : η ≠ 0 := H.hη.ne'
  have h2 : η * (b + ε1 / η - b) = ε1 := by field_simp; ring
  linarith [H.hE0]

lemma ex_xr_ge {b : ℝ} (hb : bmf D n k η c1 ≤ b) : c1 ≤ xroot D n k η c1 D.hi b := by
  apply xroot_ge H.hk H.hkn H.hη (ex_c1h H).le H.hκ H.hκη H.hlipR
  unfold phiC
  rw [clampS_of_mem ⟨le_rfl, (ex_c1h H).le⟩]
  have h1 : c1 - b ≤ QE D n k c1 / η := by unfold bmf at hb; linarith
  have : η * (c1 - b) ≤ QE D n k c1 := by
    calc η * (c1 - b) ≤ η * (QE D n k c1 / η) := mul_le_mul_of_nonneg_left h1 H.hη.le
      _ = QE D n k c1 := by have hη0 : η ≠ 0 := H.hη.ne'; field_simp
  linarith

lemma ex_sB_le {b : ℝ} (hb : b ≤ bM) : sBf D n k η c0 b ≤ c0 - d0 :=
  max_le H.hlod (by linarith [ex_xs_le H b, H.e5])

lemma ex_rB_ge {b : ℝ} (hb : bmf D n k η c1 ≤ b) : c1 ≤ rBf D n k η c1 b :=
  le_min (ex_c1h H).le (ex_xr_ge H hb)

omit H in
lemma ex_lo_sB (b : ℝ) : D.lo ≤ sBf D n k η c0 b := le_max_left _ _
omit H in
lemma ex_rB_hi (b : ℝ) : rBf D n k η c1 b ≤ D.hi := min_le_left _ _
lemma ex_b_sB (b : ℝ) : b ≤ sBf D n k η c0 b := (ex_xs_ge H b).trans (le_max_right _ _)

lemma ex_sB_lt_rB {b : ℝ} (hb : b ∈ Icc (bmf D n k η c1) bM) :
    sBf D n k η c0 b < rBf D n k η c1 b :=
  lt_of_le_of_lt (ex_sB_le H hb.2) (by linarith [ex_rB_ge H hb.1, H.hc01, H.hd0])

lemma ex_R5 {b : ℝ} (hb : b ≤ bM) {θ : ℝ} (hθ : θ ∈ Icc (sBf D n k η c0 b) c0)
    (hlt : sBf D n k η c0 b < θ) : QE D n k θ < η * (θ - b) := by
  have h1 : xroot D n k η D.lo c0 b < θ := lt_of_le_of_lt (le_max_right _ _) hlt
  have := phiC_anti (ex_lo0 H).le H.hκ H.hκη H.hlipL b h1
  rw [xroot_spec H.hk H.hkn H.hη b] at this
  unfold phiC at this
  rw [clampS_of_mem ⟨(ex_lo_sB b).trans hθ.1, hθ.2⟩] at this
  linarith

lemma ex_R4 {b : ℝ} (hb : b ≤ bM) : QE D n k (sBf D n k η c0 b) ≤ η * (sBf D n k η c0 b - b) := by
  have hs := xroot_spec (D := D) (a := D.lo) (c := c0) H.hk H.hkn H.hη b
  unfold phiC at hs
  unfold sBf
  by_cases h : D.lo ≤ xroot D n k η D.lo c0 b
  · rw [max_eq_right h]
    rw [clampS_of_mem ⟨h, (ex_xs_le H b).trans (by linarith [H.e5, H.hd0])⟩] at hs
    linarith
  · push Not at h
    rw [max_eq_left h.le]
    rw [clampS_of_le (ex_lo0 H).le h.le, QE_lo H.hkn] at hs
    rw [QE_lo H.hkn]
    have h2 := mul_pos H.hη (show 0 < D.lo - xroot D n k η D.lo c0 b by linarith)
    nlinarith

lemma ex_R3 {b : ℝ} (hb : b ≤ bM) (hlt : D.lo < sBf D n k η c0 b) :
    QE D n k (sBf D n k η c0 b) = η * (sBf D n k η c0 b - b) := by
  unfold sBf at hlt ⊢
  have h : D.lo ≤ xroot D n k η D.lo c0 b := by
    by_contra h'; push Not at h'
    rw [max_eq_left h'.le] at hlt; exact lt_irrefl _ hlt
  rw [max_eq_right h]
  have hs := xroot_spec (D := D) (a := D.lo) (c := c0) H.hk H.hkn H.hη b
  unfold phiC at hs
  rw [clampS_of_mem ⟨h, (ex_xs_le H b).trans (by linarith [H.e5, H.hd0])⟩] at hs
  linarith

lemma ex_R7 {b : ℝ} (hb : bmf D n k η c1 ≤ b) (hlt : rBf D n k η c1 b < D.hi) :
    QE D n k (rBf D n k η c1 b) = η * (rBf D n k η c1 b - b) := by
  unfold rBf at hlt ⊢
  have h : xroot D n k η c1 D.hi b ≤ D.hi := by
    by_contra h'; push Not at h'
    rw [min_eq_left h'.le] at hlt; exact lt_irrefl _ hlt
  rw [min_eq_right h]
  have hs := xroot_spec (D := D) (a := c1) (c := D.hi) H.hk H.hkn H.hη b
  unfold phiC at hs
  rw [clampS_of_mem ⟨ex_xr_ge H hb, h⟩] at hs
  linarith

lemma ex_R8 {b : ℝ} (hb : bmf D n k η c1 ≤ b) {θ : ℝ} (hθ : θ ∈ Icc c1 (rBf D n k η c1 b)) :
    η * (θ - b) ≤ QE D n k θ := by
  have h1 : θ ≤ xroot D n k η c1 D.hi b := hθ.2.trans (min_le_right _ _)
  have h2 : θ ≤ D.hi := hθ.2.trans (min_le_left _ _)
  have := (phiC_anti (ex_c1h H).le H.hκ H.hκη H.hlipR b).antitone h1
  rw [xroot_spec H.hk H.hkn H.hη b] at this
  unfold phiC at this
  rw [clampS_of_mem ⟨hθ.1, h2⟩] at this
  linarith

end Ex

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

noncomputable def mBf (D : ValueDist) (n k : ℕ) (η α c0 c1 b : ℝ) : ℝ :=
  Classical.epsilon (fun m => F3 D α (sBf D n k η c0 b) (rBf D n k η c1 b) m = 0)
noncomputable def tBf (D : ValueDist) (n k : ℕ) (η α c0 c1 b : ℝ) : ℝ :=
  min (rBf D n k η c1 b) (mBf D n k η α c0 c1 b / α)
noncomputable def Gf (D : ValueDist) (n k : ℕ) (η c0 b x : ℝ) : ℝ :=
  ∫ θ in Icc (sBf D n k η c0 b) x, (QE D n k θ - η * (θ - b)) ∂D.law
noncomputable def MBal (D : ValueDist) (n k : ℕ) (η α c0 c1 b : ℝ) : ℝ :=
  (Aprim D n k η (tBf D n k η α c0 c1 b) + η * b * D.cdf (tBf D n k η α c0 c1 b)) -
    (Aprim D n k η (sBf D n k η c0 b) + η * b * D.cdf (sBf D n k η c0 b))

lemma gint (n k : ℕ) (η b : ℝ) : Integrable (fun θ => QE D n k θ - η * (θ - b)) D.law :=
  integrable_of_contOn ((QE_continuous n k).sub
    (by fun_prop : Continuous fun θ : ℝ => η * (θ - b))).continuousOn

lemma gcont (n k : ℕ) (η b : ℝ) : Continuous (fun θ => QE D n k θ - η * (θ - b)) :=
  (QE_continuous n k).sub (by fun_prop)

section Ex2
variable {n k : ℕ} {η α β B κ ε1 c0 c1 d0 bM w : ℝ} (H : ExHyp D n k η α β B κ ε1 c0 c1 d0 bM w)
include H

lemma ex_sB_cont : Continuous (sBf D n k η c0) :=
  continuous_const.max (xroot_continuous H.hk H.hkn H.hη (ex_lo0 H).le H.hκ H.hκη H.hlipL)

lemma ex_rB_cont : Continuous (rBf D n k η c1) :=
  continuous_const.min (xroot_continuous H.hk H.hkn H.hη (ex_c1h H).le H.hκ H.hκη H.hlipR)

lemma ex_mB_spec {b : ℝ} (hb : b ∈ Icc (bmf D n k η c1) bM) :
    F3 D α (sBf D n k η c0 b) (rBf D n k η c1 b) (mBf D n k η α c0 c1 b) = 0 :=
  Classical.epsilon_spec (F3_root H.hα0 H.hα1 (ex_lo_sB b) (ex_sB_lt_rB H hb) (ex_rB_hi b))

lemma ex_mB_props {b : ℝ} (hb : b ∈ Icc (bmf D n k η c1) bM) :
    ∫ θ, cw3 α (sBf D n k η c0 b) (mBf D n k η α c0 c1 b) (rBf D n k η c1 b) θ ∂D.law = 0 ∧
      α * sBf D n k η c0 b + (1 - α) ≤ mBf D n k η α c0 c1 b ∧
      mBf D n k η α c0 c1 b ≤ α * rBf D n k η c1 b + (1 - α) :=
  F3_root_props H.hα0 H.hα1 (ex_lo_sB b) (ex_sB_lt_rB H hb) (ex_rB_hi b) (ex_mB_spec H hb)

lemma ex_mB_cont : ContinuousOn (mBf D n k η α c0 c1) (Icc (bmf D n k η c1) bM) := by
  refine implicit_cont (φ := fun b m => F3 D α (sBf D n k η c0 b) (rBf D n k η c1 b) m) ?_
    (fun b hb => F3_anti H.hα0 H.hα1 (ex_lo_sB b) (ex_sB_lt_rB H hb) (ex_rB_hi b))
    (fun b hb => ex_mB_spec H hb)
  intro b _ m
  have hs := ex_sB_cont H
  have hr := ex_rB_cont H
  have h1 := F3_continuousAt (D := D) H.hα0 H.hα1 (sBf D n k η c0 b, m, rBf D n k η c1 b)
  have h2 : ContinuousAt (fun p : ℝ × ℝ =>
      ((sBf D n k η c0 p.1, p.2, rBf D n k η c1 p.1) : ℝ × ℝ × ℝ)) (b, m) := by
    fun_prop
  exact ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => F3 D α p.1 p.2.2 p.2.1)
    (f := fun p : ℝ × ℝ => ((sBf D n k η c0 p.1, p.2, rBf D n k η c1 p.1) : ℝ × ℝ × ℝ))
    (x := (b, m)) h1 h2

lemma ex_tB_cont : ContinuousOn (tBf D n k η α c0 c1) (Icc (bmf D n k η c1) bM) :=
  continuous_min.comp_continuousOn ((ex_rB_cont H).continuousOn.prodMk ((ex_mB_cont H).div_const α))

lemma ex_sB_lt_tB {b : ℝ} (hb : b ∈ Icc (bmf D n k η c1) bM) :
    sBf D n k η c0 b < tBf D n k η α c0 c1 b := by
  refine lt_min (ex_sB_lt_rB H hb) ?_
  rw [lt_div_iff₀ H.hα0]
  have := (ex_mB_props H hb).2.1
  nlinarith [H.hα1]

omit H in
lemma tB_le_rB (b : ℝ) : tBf D n k η α c0 c1 b ≤ rBf D n k η c1 b := min_le_left _ _

lemma ex_MBal_eq {b : ℝ} (hb : b ∈ Icc (bmf D n k η c1) bM) :
    MBal D n k η α c0 c1 b = Gf D n k η c0 b (tBf D n k η α c0 c1 b) :=
  (G_eq_prim (ex_sB_lt_tB H hb).le).symm

lemma ex_MBal_cont : ContinuousOn (MBal D n k η α c0 c1) (Icc (bmf D n k η c1) bM) := by
  have hA := Aprim_cont (D := D) n k η
  have hF := cdf_continuous (D := D)
  have ht := ex_tB_cont H
  have hs := ex_sB_cont H
  unfold MBal
  exact ((hA.comp_continuousOn ht).add ((continuousOn_const.mul continuousOn_id).mul
    (hF.comp_continuousOn ht))).sub ((hA.comp hs).continuousOn.add
    ((continuousOn_const.mul continuousOn_id).mul (hF.comp hs).continuousOn))

end Ex2

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

section Ex3
variable {n k : ℕ} {η α β B κ ε1 c0 c1 d0 bM w : ℝ} (H : ExHyp D n k η α β B κ ε1 c0 c1 d0 bM w)
include H

lemma ex_Gneg_left {b : ℝ} (hb : b ≤ bM) {x : ℝ} (hsx : sBf D n k η c0 b < x) (hxc0 : x ≤ c0) :
    Gf D n k η c0 b x < 0 := by
  have := setIntegral_Icc_pos_of_cont (D := D) (h := fun θ => -(QE D n k θ - η * (θ - b)))
    (ex_lo_sB b) hsx (hxc0.trans (by linarith [H.hc01, ex_c1h H])) (gcont n k η b).neg
    (fun θ hθ => by
      rcases eq_or_lt_of_le hθ.1 with he | hlt
      · rw [← he]; have := ex_R4 H hb; linarith
      · have := ex_R5 H hb ⟨hθ.1, hθ.2.trans hxc0⟩ hlt; linarith)
    (θ0 := x) ⟨hsx.le, le_rfl⟩ (by
      have := ex_R5 H hb ⟨hsx.le, hxc0⟩ hsx; linarith)
  rw [integral_neg] at this
  unfold Gf; linarith

lemma ex_Gneg_right {b : ℝ} (hb : b ≤ bM) {x : ℝ} (hxc0 : c0 < x) (hxc : x ≤ c1) :
    Gf D n k η c0 b x < 0 := by
  have hs0 := ex_sB_le H hb
  have hEm := QE_mono (D := D) H.hk H.hkn
  set a' := c0 - d0 / 2 with ha'
  have hd0 := H.hd0
  have hsa : sBf D n k η c0 b ≤ a' := by linarith
  have ha'c0 : a' ≤ c0 := by linarith
  have hlo_a' : D.lo ≤ a' := (ex_lo_sB b).trans hsa
  have e1 := Icc_split (gint (D := D) n k η b) hsa ha'c0
  have e2 := Icc_split (gint (D := D) n k η b) (hsa.trans ha'c0) hxc0.le
  have i1 : ∫ θ in Icc (sBf D n k η c0 b) a', (QE D n k θ - η * (θ - b)) ∂D.law ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Icc
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with he | hlt
    · rw [← he]; have := ex_R4 H hb; linarith
    · have := ex_R5 H hb ⟨hθ.1, hθ.2.trans ha'c0⟩ hlt; linarith
  have i2 : ∫ θ in Icc a' c0, (QE D n k θ - η * (θ - b)) ∂D.law ≤
      (-(η * d0 / 4)) * (D.cdf c0 - D.cdf a') := by
    apply setIntegral_Icc_le_const ha'c0 ((gint n k η b).integrableOn)
    intro θ hθ
    have h1 : QE D n k θ ≤ ε1 := (hEm hθ.2).trans H.hE0
    have h2 : d0 / 2 ≤ θ - b := by have := ex_b_sB H b; linarith [hθ.1]
    have h3 : η * (d0 / 2) ≤ η * (θ - b) := mul_le_mul_of_nonneg_left h2 H.hη.le
    linarith [H.e6a]
  have i3 : ∫ θ in Icc c0 x, (QE D n k θ - η * (θ - b)) ∂D.law ≤ 1 * (D.cdf x - D.cdf c0) := by
    apply setIntegral_Icc_le_const hxc0.le ((gint n k η b).integrableOn)
    intro θ hθ
    have h1 := QE_le_one' (D := D) H.hk H.hkn θ
    have h2 : 0 ≤ θ - b := by linarith [ex_b_sB H b, hθ.1]
    nlinarith [H.hη]
  have hF1 : β * (c0 - a') ≤ D.cdf c0 - D.cdf a' :=
    cdf_sub_ge D H.hfβ hlo_a' ha'c0 (by linarith [H.hc01, ex_c1h H])
  have hF2 : D.cdf x - D.cdf c0 ≤ B * (x - c0) :=
    cdf_sub_le D H.hfB (ex_lo0 H).le hxc0.le (hxc.trans (ex_c1h H).le)
  have hF3 : B * (x - c0) ≤ B * (c1 - c0) :=
    mul_le_mul_of_nonneg_left (by linarith) (ex_B0 H)
  have hca : c0 - a' = d0 / 2 := by rw [ha']; ring
  rw [hca] at hF1
  have h4 : (-(η * d0 / 4)) * (D.cdf c0 - D.cdf a') ≤ (-(η * d0 / 4)) * (β * (d0 / 2)) :=
    mul_le_mul_of_nonpos_left hF1 (by nlinarith [H.hη])
  have h5 : (-(η * d0 / 4)) * (β * (d0 / 2)) = -(β * η * d0 ^ 2 / 8) := by ring
  unfold Gf
  linarith [H.e6b]

lemma ex_Gneg {b : ℝ} (hb : b ≤ bM) {x : ℝ} (hsx : sBf D n k η c0 b < x) (hxc : x ≤ c1) :
    Gf D n k η c0 b x < 0 := by
  by_cases hxc0 : x ≤ c0
  · exact ex_Gneg_left H hb hsx hxc0
  · exact ex_Gneg_right H hb (not_le.1 hxc0) hxc

lemma ex_Gmono {b : ℝ} (hb : b ∈ Icc (bmf D n k η c1) bM) {x y : ℝ} (hx : c1 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ rBf D n k η c1 b) : Gf D n k η c0 b x ≤ Gf D n k η c0 b y := by
  have hsx : sBf D n k η c0 b ≤ x := by linarith [ex_sB_le H hb.2, H.hc01, H.hd0]
  have := Icc_split (gint (D := D) n k η b) hsx hxy
  unfold Gf
  rw [this]
  have : 0 ≤ ∫ θ in Icc x y, (QE D n k θ - η * (θ - b)) ∂D.law := by
    apply setIntegral_nonneg measurableSet_Icc
    intro θ hθ
    have := ex_R8 H hb.1 ⟨hx.trans hθ.1, hθ.2.trans hy⟩
    linarith
  linarith

lemma ex_xr_bm : xroot D n k η c1 D.hi (bmf D n k η c1) = c1 := by
  have hc1h := ex_c1h H
  have h0 : phiC D n k η c1 D.hi (bmf D n k η c1) c1 = 0 := by
    unfold phiC bmf
    rw [clampS_of_mem ⟨le_rfl, hc1h.le⟩]
    have hη0 : η ≠ 0 := H.hη.ne'
    field_simp; ring
  exact le_antisymm (xroot_le H.hk H.hkn H.hη hc1h.le H.hκ H.hκη H.hlipR _ c1 h0.le)
    (xroot_ge H.hk H.hkn H.hη hc1h.le H.hκ H.hκη H.hlipR _ c1 h0.ge)

lemma ex_MB_neg : MBal D n k η α c0 c1 (bmf D n k η c1) < 0 := by
  have hbmI : bmf D n k η c1 ∈ Icc (bmf D n k η c1) bM := ⟨le_rfl, ex_bmM H⟩
  rw [ex_MBal_eq H hbmI]
  apply ex_Gneg H (ex_bmM H) (ex_sB_lt_tB H hbmI)
  have : rBf D n k η c1 (bmf D n k η c1) = c1 := by
    unfold rBf; rw [ex_xr_bm H]; exact min_eq_right (ex_c1h H).le
  exact (tB_le_rB _).trans this.le

end Ex3

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

section Ex4
variable {n k : ℕ} {η α β B κ ε1 c0 c1 d0 bM w : ℝ} (H : ExHyp D n k η α β B κ ε1 c0 c1 d0 bM w)
include H

lemma ex_bM_c1 : bM ≤ c1 := by
  linarith [H.e5, H.hd0, H.hc01, div_nonneg H.hε1 H.hη.le]

lemma ex_Gx : 0 < Gf D n k η c0 bM (c1 + w) := by
  have hEm := QE_mono (D := D) H.hk H.hkn
  have hη := H.hη
  have hsc1 : sBf D n k η c0 bM ≤ c1 := by linarith [ex_sB_le H le_rfl, H.hd0, H.hc01]
  have hc1x : c1 ≤ c1 + w := by linarith [H.hw]
  have hbs := ex_b_sB H bM
  have hc1bM := ex_bM_c1 H
  have e := Icc_split (gint (D := D) n k η bM) hsc1 hc1x
  have i1 : (-(η * (c1 - bM))) * (D.cdf c1 - D.cdf (sBf D n k η c0 bM)) ≤
      ∫ θ in Icc (sBf D n k η c0 bM) c1, (QE D n k θ - η * (θ - bM)) ∂D.law := by
    apply setIntegral_Icc_ge_const hsc1 ((gint n k η bM).integrableOn)
    intro θ hθ
    have := QE_nonneg (D := D) n k θ
    have : η * (θ - bM) ≤ η * (c1 - bM) := mul_le_mul_of_nonneg_left (by linarith [hθ.2]) hη.le
    linarith
  have i2 : (1 / 2) * (D.cdf (c1 + w) - D.cdf c1) ≤
      ∫ θ in Icc c1 (c1 + w), (QE D n k θ - η * (θ - bM)) ∂D.law := by
    apply setIntegral_Icc_ge_const hc1x ((gint n k η bM).integrableOn)
    intro θ hθ
    have h1 := (hEm hθ.1).trans' H.hE1
    have : η * (θ - bM) ≤ η * (c1 + w - bM) :=
      mul_le_mul_of_nonneg_left (by linarith [hθ.2]) hη.le
    linarith [H.e8]
  have hF1 : D.cdf c1 - D.cdf (sBf D n k η c0 bM) ≤ B * (c1 - sBf D n k η c0 bM) :=
    cdf_sub_le D H.hfB (ex_lo_sB bM) hsc1 (ex_c1h H).le
  have hF2 : β * (c1 + w - c1) ≤ D.cdf (c1 + w) - D.cdf c1 :=
    cdf_sub_ge D H.hfβ (by linarith [ex_lo0 H, H.hc01]) hc1x H.hxh.le
  have hB0 := ex_B0 H
  have h3 : (-(η * (c1 - bM))) * (B * (c1 - sBf D n k η c0 bM)) ≤
      (-(η * (c1 - bM))) * (D.cdf c1 - D.cdf (sBf D n k η c0 bM)) :=
    mul_le_mul_of_nonpos_left hF1 (by nlinarith)
  have h4 : B * (c1 - sBf D n k η c0 bM) ≤ B * (c1 - bM) :=
    mul_le_mul_of_nonneg_left (by linarith) hB0
  have h5 : η * (c1 - bM) * (B * (c1 - sBf D n k η c0 bM)) ≤ η * (c1 - bM) * (B * (c1 - bM)) :=
    mul_le_mul_of_nonneg_left h4 (by nlinarith)
  have h6 : β * (c1 + w - c1) = β * w := by ring
  have h7 : η * (c1 - bM) * (B * (c1 - bM)) = B * η * (c1 - bM) ^ 2 := by ring
  unfold Gf
  rw [e]
  nlinarith [H.e9]

lemma ex_xr_bM : c1 + w ≤ rBf D n k η c1 bM := by
  refine le_min H.hxh.le ?_
  apply xroot_ge H.hk H.hkn H.hη (ex_c1h H).le H.hκ H.hκη H.hlipR
  unfold phiC
  rw [clampS_of_mem ⟨by linarith [H.hw], H.hxh.le⟩]
  have h1 := (QE_mono (D := D) H.hk H.hkn (show c1 ≤ c1 + w by linarith [H.hw])).trans' H.hE1
  linarith [H.e8]

lemma ex_xm_bM : c1 + w ≤ mBf D n k η α c0 c1 bM / α := by
  have hbMI : bM ∈ Icc (bmf D n k η c1) bM := ⟨ex_bmM H, le_rfl⟩
  have hα0 := H.hα0
  rw [le_div_iff₀ hα0]
  by_contra hcon; push Not at hcon
  have hanti := F3_anti (D := D) hα0 H.hα1 (ex_lo_sB bM) (ex_sB_lt_rB H hbMI) (ex_rB_hi bM) hcon
  beta_reduce at hanti
  rw [ex_mB_spec H hbMI, mul_comm] at hanti
  set s := sBf D n k η c0 bM with hs
  set r := rBf D n k η c1 bM with hr
  set xh := c1 + w with hxh
  have hxr := ex_xr_bM H
  have hsx : s ≤ xh := by linarith [ex_sB_le H le_rfl, H.hd0, H.hc01, H.hw]
  have hbs : bM ≤ s := ex_b_sB H bM
  have hval : F3 D α s r (α * xh) =
      ∫ θ in Icc s r, ((1 - α) - max (α * xh - α * θ) 0) ∂D.law := by
    unfold F3
    rw [min_eq_right (by nlinarith), sub_zero, cw3_eq_ind α s _ r (ex_sB_lt_rB H hbMI).le,
      integral_indicator measurableSet_Ico, setIntegral_congr_set (Ico_ae_eq_Icc (μ := D.law))]
  have kint : Integrable (fun θ => (1 - α) - max (α * xh - α * θ) 0) D.law :=
    integrable_of_contOn (by fun_prop)
  have e := Icc_split kint hsx hxr
  have i1 : (-(α * (xh - s))) * (D.cdf xh - D.cdf s) ≤
      ∫ θ in Icc s xh, ((1 - α) - max (α * xh - α * θ) 0) ∂D.law := by
    apply setIntegral_Icc_ge_const hsx kint.integrableOn
    intro θ hθ
    have : max (α * xh - α * θ) 0 ≤ α * (xh - s) := by
      apply max_le
      · have := mul_le_mul_of_nonneg_left hθ.1 hα0.le; nlinarith
      · nlinarith
    linarith [H.hα1]
  have i2 : (1 - α) * (D.cdf r - D.cdf xh) ≤
      ∫ θ in Icc xh r, ((1 - α) - max (α * xh - α * θ) 0) ∂D.law := by
    apply setIntegral_Icc_ge_const hxr kint.integrableOn
    intro θ hθ
    have : α * xh - α * θ ≤ 0 := by nlinarith [hθ.1]
    rw [max_eq_right this]; linarith
  have hB0 := ex_B0 H
  have hF1 : D.cdf xh - D.cdf s ≤ B * (xh - s) :=
    cdf_sub_le D H.hfB (ex_lo_sB bM) hsx H.hxh.le
  have hF2 : β * (r - xh) ≤ D.cdf r - D.cdf xh :=
    cdf_sub_ge D H.hfβ (by linarith [ex_lo0 H, H.hc01, H.hw]) hxr (ex_rB_hi bM)
  have hrx : min (D.hi - xh) (1 / (2 * η)) ≤ r - xh := by
    by_cases hrh : r < D.hi
    · apply min_le_of_right_le
      have h1 := ex_R7 H (ex_bmM H) hrh
      have h2 : 1 - ε1 ≤ QE D n k r :=
        H.hE1.trans (QE_mono (D := D) H.hk H.hkn (ex_rB_ge H (ex_bmM H)))
      have h3 : η * (r - bM) - η * (xh - bM) = η * (r - xh) := by ring
      have h4 : 1 / 2 ≤ η * (r - xh) := by linarith [H.e8]
      rw [div_le_iff₀ (by linarith [H.hη])]
      nlinarith
    · push Not at hrh
      exact min_le_of_left_le (by linarith [ex_rB_hi (D := D) (n := n) (k := k) (η := η) (c1 := c1) bM])
  have hxs_bM : xh - s ≤ xh - bM := by linarith
  have hxs0 : 0 ≤ xh - s := by linarith
  have h3 : (-(α * (xh - s))) * (B * (xh - s)) ≤ (-(α * (xh - s))) * (D.cdf xh - D.cdf s) :=
    mul_le_mul_of_nonpos_left hF1 (by nlinarith)
  have h4 : (xh - s) ^ 2 ≤ (xh - bM) ^ 2 := pow_le_pow_left₀ hxs0 hxs_bM 2
  have h5 : (1 - α) * β * min (D.hi - xh) (1 / (2 * η)) ≤ (1 - α) * β * (r - xh) :=
    mul_le_mul_of_nonneg_left hrx (by nlinarith [H.hα1, H.hβ])
  have h6 := mul_le_mul_of_nonneg_left h4 (by nlinarith : 0 ≤ α * B)
  have h7 : (1 - α) * β * (r - xh) ≤ (1 - α) * (D.cdf r - D.cdf xh) := by
    have := mul_le_mul_of_nonneg_left hF2 (by linarith [H.hα1] : (0:ℝ) ≤ 1 - α)
    linarith
  have h8 : (-(α * (xh - s))) * (B * (xh - s)) = -(α * B * (xh - s) ^ 2) := by ring
  have hpos : 0 < F3 D α s r (α * xh) := by
    rw [hval, e]
    linarith [H.e10]
  linarith

lemma ex_MB_pos : 0 < MBal D n k η α c0 c1 bM := by
  have hbMI : bM ∈ Icc (bmf D n k η c1) bM := ⟨ex_bmM H, le_rfl⟩
  rw [ex_MBal_eq H hbMI]
  have hxt : c1 + w ≤ tBf D n k η α c0 c1 bM := le_min (ex_xr_bM H) (ex_xm_bM H)
  have := ex_Gmono H hbMI (x := c1 + w) (by linarith [H.hw]) hxt (tB_le_rB bM)
  linarith [ex_Gx H]

end Ex4

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

theorem params4_exist {n k : ℕ} {η α β B κ ε1 c0 c1 d0 bM w : ℝ}
    (H : ExHyp D n k η α β B κ ε1 c0 c1 d0 bM w) :
    ∃ b s t r m : ℝ, CandHyp4 D n k η b s t r ∧ ∫ θ, cw3 α s m r θ ∂D.law = 0 ∧
      α * s + (1 - α) ≤ m ∧ m ≤ α * r + (1 - α) ∧ 0 < m ∧ α * t ≤ m ∧
      (t < r → m ≤ α * t) ∧ s ≤ c0 ∧ c1 ≤ t := by
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc (ex_bmM H) (ex_MBal_cont H)
    ⟨(ex_MB_neg H).le, (ex_MB_pos H).le⟩
  have hGt : Gf D n k η c0 b (tBf D n k η α c0 c1 b) = 0 := by
    rw [← ex_MBal_eq H hb]; exact hb0
  have hc1t : c1 < tBf D n k η α c0 c1 b := by
    by_contra hcon; push Not at hcon
    have := ex_Gneg H hb.2 (ex_sB_lt_tB H hb) hcon
    linarith
  obtain ⟨hC, hJ, hJr⟩ := ex_mB_props H hb
  have hm0 : 0 < mBf D n k η α c0 c1 b := by
    nlinarith [ex_lo_sB (D := D) (n := n) (k := k) (η := η) (c0 := c0) b, D.lo_nonneg, H.hα0, H.hα1]
  have htm : tBf D n k η α c0 c1 b ≤ mBf D n k η α c0 c1 b / α := min_le_right _ _
  refine ⟨b, sBf D n k η c0 b, tBf D n k η α c0 c1 b, rBf D n k η c1 b,
    mBf D n k η α c0 c1 b, ?_, hC, hJ, hJr, hm0, ?_, ?_,
    (ex_sB_le H hb.2).trans (by linarith [H.hd0]), hc1t.le⟩
  · exact {
      hk := H.hk
      hkn := H.hkn
      hη := H.hη
      hs := ex_lo_sB b
      hst := (ex_sB_lt_tB H hb).le
      htr := tB_le_rB b
      hrh := ex_rB_hi b
      hbs := ex_b_sB H b
      hsE := ex_R4 H hb.2
      hsE' := ex_R3 H hb.2
      hlipL := fun x y hx hxy hy => by
        have := H.hlipL x y hx hxy (hy.trans ((ex_sB_le H hb.2).trans (by linarith [H.hd0])))
        have : κ * (y - x) ≤ η * (y - x) := mul_le_mul_of_nonneg_right H.hκη.le (by linarith)
        linarith
      hlipR := fun x y hx hxy hy => by
        have := H.hlipR x y ((ex_rB_ge H hb.1).trans hx) hxy hy
        have : κ * (y - x) ≤ η * (y - x) := mul_le_mul_of_nonneg_right H.hκη.le (by linarith)
        linarith
      hrE := ex_R7 H hb.1
      hgap := fun θ hθ => ex_R8 H hb.1 ⟨hc1t.le.trans hθ.1, hθ.2⟩
      hG := fun x hx => by
        rcases eq_or_lt_of_le hx.1 with he | hlt
        · rw [← he, Icc_self]; exact (setIntegral_measure_zero _ (measure_singleton _)).le
        · by_cases hxc : x ≤ c1
          · exact (ex_Gneg H hb.2 hlt hxc).le
          · push Not at hxc
            have := ex_Gmono H hb hxc.le hx.2 (tB_le_rB b)
            unfold Gf at this hGt
            linarith
      hMB := hGt }
  · rw [le_div_iff₀ H.hα0] at htm; linarith
  · intro htr
    have : tBf D n k η α c0 c1 b = mBf D n k η α c0 c1 b / α := by
      unfold tBf at htr ⊢
      rcases le_total (rBf D n k η c1 b) (mBf D n k η α c0 c1 b / α) with h | h
      · rw [min_eq_left h] at htr; exact absurd htr (lt_irrefl _)
      · exact min_eq_right h
    rw [this, mul_div_cancel₀ _ H.hα0.ne']

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra

noncomputable def e0f (β B η d : ℝ) : ℝ := β * η * d ^ 2 / (32 * B)
noncomputable def Xf (β B η d : ℝ) : ℝ := 2 * e0f β B η d + 5 * d / 4
noncomputable def wf (β B η d : ℝ) : ℝ := 9 * B * η * Xf β B η d ^ 2 / β

lemma e0f_cont (β B η : ℝ) : Continuous (e0f β B η) := by unfold e0f; fun_prop
lemma Xf_cont (β B η : ℝ) : Continuous (Xf β B η) := by unfold Xf; have := e0f_cont β B η; fun_prop
lemma wf_cont (β B η : ℝ) : Continuous (wf β B η) := by unfold wf; have := Xf_cont β B η; fun_prop

lemma choose_consts {β B η α lo θc hi : ℝ} (hβ : 0 < β) (hB : 0 < B) (hη : 0 < η)
    (hα0 : 0 < α) (hα1 : α < 1) (hlo : lo < θc) (hhi : θc < hi) :
    ∃ d0 : ℝ, 0 < d0 ∧ d0 < 4 * (hi - lo) ∧ lo ≤ θc - e0f β B η d0 - d0 ∧
      θc + e0f β B η d0 + wf β B η d0 < hi ∧
      Xf β B η d0 ≤ (1 - η * d0 / 4) / η ∧
      η * (Xf β B η d0 + wf β B η d0) ≤ 1 / 2 - η * d0 / 4 ∧
      α * B * (Xf β B η d0 + wf β B η d0) ^ 2 <
        (1 - α) * β * (hi - (θc + e0f β B η d0 + wf β B η d0)) ∧
      α * B * (Xf β B η d0 + wf β B η d0) ^ 2 < (1 - α) * β * (1 / (2 * η)) := by
  have he := e0f_cont β B η
  have hX := Xf_cont β B η
  have hw := wf_cont β B η
  have v0 : e0f β B η 0 = 0 := by simp [e0f]
  have vX : Xf β B η 0 = 0 := by simp [Xf, v0]
  have vw : wf β B η 0 = 0 := by simp [wf, vX]
  have T : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → f 0 < g 0 → ∀ᶠ d in 𝓝[>] (0:ℝ), f d < g d :=
    fun hf hg h => ((hf.tendsto 0).eventually_lt (hg.tendsto 0) h).filter_mono nhdsWithin_le_nhds
  have c1 := T (f := fun d => d) (g := fun _ => 4 * (hi - lo)) (by fun_prop) (by fun_prop)
    (by simp; linarith)
  have c2 := T (f := fun _ => lo) (g := fun d => θc - e0f β B η d - d) (by fun_prop) (by fun_prop)
    (by simp [v0]; linarith)
  have c3 := T (f := fun d => θc + e0f β B η d + wf β B η d) (g := fun _ => hi) (by fun_prop)
    (by fun_prop) (by simp [v0, vw]; linarith)
  have c4 := T (f := fun d => Xf β B η d) (g := fun d => (1 - η * d / 4) / η) hX (by fun_prop)
    (by simp [vX]; positivity)
  have c5 := T (f := fun d => η * (Xf β B η d + wf β B η d)) (g := fun d => 1 / 2 - η * d / 4)
    (by fun_prop) (by fun_prop) (by simp [vX, vw])
  have c6 := T (f := fun d => α * B * (Xf β B η d + wf β B η d) ^ 2)
    (g := fun d => (1 - α) * β * (hi - (θc + e0f β B η d + wf β B η d))) (by fun_prop)
    (by fun_prop) (by
      simp only [vX, vw, v0]
      have : 0 < 1 - α := by linarith
      have : 0 < hi - (θc + 0 + 0) := by linarith
      norm_num; positivity)
  have c7 := T (f := fun d => α * B * (Xf β B η d + wf β B η d) ^ 2)
    (g := fun _ => (1 - α) * β * (1 / (2 * η))) (by fun_prop) (by fun_prop) (by
      simp only [vX, vw]
      have : 0 < 1 - α := by linarith
      norm_num; positivity)
  have cpos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (cpos.and (c1.and (c2.and (c3.and (c4.and (c5.and (c6.and c7))))))).exists
  exact ⟨d, hd, h1, h2.le, h3, h4.le, h5.le, h6, h7⟩

end SMInfra


open MeasureTheory Set Filter Topology

namespace SMInfra
open CHMSPricing.SpmMatroid StratMisrep

variable {D : ValueDist}

lemma cdf_cutoff {n k : ℕ} {θc : ℝ} (hθc : IsCutoff D n k θc) :
    D.cdf θc = 1 - (k : ℝ) / n := by
  have h1 : D.law.real (Ioi θc) = D.law.real (Ici θc) := by
    rw [Measure.real, measure_congr (Ioi_ae_eq_Ici (μ := D.law)), ← Measure.real]
  have h2 : D.law.real (Iic θc) + D.law.real (Ioi θc) = 1 := by
    have := measureReal_union (μ := D.law) (s₁ := Iic θc) (s₂ := Ioi θc)
      (Set.disjoint_left.2 fun x hx hx' => absurd hx'.out (not_lt.2 hx.out)) measurableSet_Ioi
    rw [Iic_union_Ioi, probReal_univ] at this
    linarith
  have h3 : D.cdf θc = D.law.real (Iic θc) := rfl
  have h4 : D.law.real (Ici θc) = (k : ℝ) / n := hθc.2
  linarith

lemma lip_of_hasDeriv {E : ℝ → ℝ} {κ x y : ℝ} (hE : Continuous E) (hxy : x ≤ y)
    (h : ∀ θ ∈ Ioo x y, ∃ d, d ≤ κ ∧ HasDerivAt E d θ) : E y - E x ≤ κ * (y - x) := by
  rcases eq_or_lt_of_le hxy with he | hlt
  · rw [he]; simp
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope E hlt hE.continuousOn
    (fun θ hθ => (h θ hθ).choose_spec.2.differentiableAt.differentiableWithinAt)
  obtain ⟨d, hd, hD⟩ := h c hc
  rw [hD.deriv, eq_div_iff (by linarith)] at hcd
  have : d * (y - x) ≤ κ * (y - x) := mul_le_mul_of_nonneg_right hd (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
theorem theorem_4_main (D : ValueDist) (η : ℝ) (hη : 0 < η) (n k : ℕ) (hk : 0 < k) (hkn : k < n)
    (b1lo b1hi b2 : ℝ) (hA : Assumption1 D b1lo b1hi b2) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (θc : ℝ) (hθc : IsCutoff D n k θc) :
    ∃ Z : ℕ, ∀ z ≥ Z, ∀ Q U : ℝ → ℝ, IsOptimal D η α (z * n) (z * k) Q U →
      ∃ θ1 θ2 θ3 : ℝ, D.lo ≤ θ1 ∧ θ1 < θc ∧ θc < θ2 ∧ θ2 ≤ θ3 ∧ θ3 ≤ D.hi ∧
        NoTension D η (z * n) (z * k) Q U D.lo θ1 ∧ NoTension D η (z * n) (z * k) Q U θ3 D.hi ∧
        NoEffort D η (z * n) (z * k) Q U θ1 θ2 ∧ Efficient D η (z * n) (z * k) Q U θ2 θ3 := by
  have hfc := f_continuousOn (D := D) hA
  obtain ⟨hβ, hB, -, hfA⟩ := hA
  have hfβ : ∀ θ ∈ Icc D.lo D.hi, b1lo ≤ D.f θ := fun θ hθ => (hfA θ hθ).1
  have hfB : ∀ θ ∈ Icc D.lo D.hi, D.f θ ≤ b1hi := fun θ hθ => (hfA θ hθ).2.1
  have hk1 : 1 ≤ k := hk
  have hα0 := hα.1
  have hα1 := hα.2
  -- the cutoff
  have hFc := cdf_cutoff hθc
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkn' : (k : ℝ) / n < 1 := by
    rw [div_lt_one hn]; exact_mod_cast hkn
  have hk0' : 0 < (k : ℝ) / n := div_pos (by exact_mod_cast hk) hn
  have hloc : D.lo < θc := by
    rcases eq_or_lt_of_le hθc.1.1 with h | h
    · rw [← h, cdf_lo] at hFc; linarith
    · exact h
  have hchi : θc < D.hi := by
    rcases eq_or_lt_of_le hθc.1.2 with h | h
    · rw [h, cdf_hi] at hFc; linarith
    · exact h
  -- constants
  obtain ⟨d0, hd0, hd0L, hlod, hxh, he7, he8, he10a, he10b⟩ :=
    choose_consts hβ hB hη hα0 hα1 hloc hchi
  set ε0 := e0f b1lo b1hi η d0 with hε0
  set X := Xf b1lo b1hi η d0 with hX
  set w := wf b1lo b1hi η d0 with hw
  have hε0p : 0 < ε0 := by rw [hε0]; unfold e0f; positivity
  have hXdef : X = 2 * ε0 + 5 * d0 / 4 := rfl
  have hXp : 0 < X := by rw [hXdef]; positivity
  have hwdef : w = 9 * b1hi * η * X ^ 2 / b1lo := rfl
  have hwp : 0 < w := by rw [hwdef]; positivity
  set L := D.hi - D.lo with hL
  have hLp : 0 < L := by rw [hL]; linarith
  set κ := η * d0 / (4 * L) with hκ
  have hκp : 0 < κ := by rw [hκ]; positivity
  have hκη : κ < η := by
    rw [hκ, div_lt_iff₀ (by positivity)]; nlinarith
  have hκL : κ * L = η * d0 / 4 := by rw [hκ]; field_simp
  set c0 := θc - ε0 with hc0
  set c1 := θc + ε0 with hc1
  set ε1 := η * d0 / 4 with hε1
  set bM := c0 - d0 - ε1 / η with hbM
  -- derivative estimates
  obtain ⟨Z0, hZ0⟩ := Tder_small hk1 hkn (mul_pos hβ hε0p) (div_pos hκp hB)
  refine ⟨max Z0 1, fun z hz Q U hopt => ?_⟩
  have hzZ : z ≥ Z0 := le_trans (le_max_left _ _) hz
  have hz1 : 1 ≤ z := le_trans (le_max_right _ _) hz
  have hK : 1 ≤ z * k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hKN : z * k < z * n := Nat.mul_lt_mul_of_pos_left hkn (by omega)
  have hcdfgap : ∀ θ ∈ Icc D.lo D.hi, ε0 ≤ |θ - θc| →
      b1lo * ε0 ≤ |D.cdf θ - (1 - (k : ℝ) / n)| := by
    intro θ hθ hgap
    rw [← hFc]
    rcases le_total θ θc with h | h
    · have := cdf_sub_ge D hfβ hθ.1 h hθc.1.2
      have hg : ε0 ≤ θc - θ := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hgap; exact hgap
      rw [abs_sub_comm, abs_of_nonneg (by linarith [cdf_mono D h])]
      have := mul_le_mul_of_nonneg_left hg hβ.le
      linarith
    · have := cdf_sub_ge D hfβ hθc.1.1 h hθ.2
      have hg : ε0 ≤ θ - θc := by
        rw [abs_of_nonneg (by linarith)] at hgap; exact hgap
      rw [abs_of_nonneg (by linarith [cdf_mono D h])]
      have := mul_le_mul_of_nonneg_left hg hβ.le
      linarith
  have hder : ∀ θ ∈ Ioo D.lo D.hi, ε0 ≤ |θ - θc| → ∃ d, d ≤ κ ∧
      HasDerivAt (QE D (z * n) (z * k)) d θ := by
    intro θ hθ hgap
    have hθI : θ ∈ Icc D.lo D.hi := Ioo_subset_Icc_self hθ
    refine ⟨_, ?_, QE_hasDerivAt hK hKN hθ
      ((hfc θ hθI).continuousAt (Icc_mem_nhds hθ.1 hθ.2))⟩
    have hF01 : D.cdf θ ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg D θ, cdf_le_one D θ⟩
    have hT := hZ0 z hzZ (D.cdf θ) hF01 (hcdfgap θ hθI hgap)
    have hT0 := Tder_nonneg (m := z * n - 1) (K := z * k) hF01
    have hf0 : 0 ≤ D.f θ := le_trans hβ.le (hfβ θ hθI)
    calc D.f θ * Tder (z * n - 1) (z * k) (D.cdf θ) ≤ b1hi * (κ / b1hi) :=
          mul_le_mul (hfB θ hθI) hT hT0 hB.le
      _ = κ := by field_simp
  have hlipL : ∀ x y, D.lo ≤ x → x ≤ y → y ≤ c0 →
      QE D (z * n) (z * k) y - QE D (z * n) (z * k) x ≤ κ * (y - x) := by
    intro x y hx hxy hy
    apply lip_of_hasDeriv (QE_continuous _ _) hxy
    intro θ hθ
    apply hder θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
  have hlipR : ∀ x y, c1 ≤ x → x ≤ y → y ≤ D.hi →
      QE D (z * n) (z * k) y - QE D (z * n) (z * k) x ≤ κ * (y - x) := by
    intro x y hx hxy hy
    apply lip_of_hasDeriv (QE_continuous _ _) hxy
    intro θ hθ
    apply hder θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]
  have hc0lo : D.lo ≤ c0 := by linarith
  have hc1hi : c1 ≤ D.hi := by linarith
  have hE0 : QE D (z * n) (z * k) c0 ≤ ε1 := by
    have := hlipL D.lo c0 le_rfl hc0lo le_rfl
    rw [QE_lo hKN] at this
    have : κ * (c0 - D.lo) ≤ κ * L := mul_le_mul_of_nonneg_left (by linarith) hκp.le
    linarith
  have hE1 : 1 - ε1 ≤ QE D (z * n) (z * k) c1 := by
    have := hlipR c1 D.hi le_rfl hc1hi le_rfl
    rw [QE_hi hK] at this
    have : κ * (D.hi - c1) ≤ κ * L := mul_le_mul_of_nonneg_left (by linarith) hκp.le
    linarith
  have hc1bM : c1 - bM = X := by
    rw [hXdef, hc1, hbM, hc0, hε1]; field_simp; ring
  have Hex : ExHyp D (z * n) (z * k) η α b1lo b1hi κ ε1 c0 c1 d0 bM w := {
    hk := hK
    hkn := hKN
    hη := hη
    hα0 := hα0
    hα1 := hα1
    hβ := hβ
    hfβ := hfβ
    hfB := hfB
    hκ := hκp.le
    hκη := hκη
    hc01 := by linarith
    hw := hwp
    hxh := by linarith
    hd0 := hd0
    hlod := by linarith
    hlipL := hlipL
    hlipR := hlipR
    hE0 := hE0
    hE1 := hE1
    hε1 := by positivity
    e5 := by rw [hbM]; linarith
    e6a := le_refl _
    e6b := by
      have : c1 - c0 = 2 * ε0 := by rw [hc1, hc0]; ring
      rw [this, hε0]; unfold e0f
      have : b1hi * (2 * (b1lo * η * d0 ^ 2 / (32 * b1hi))) = b1lo * η * d0 ^ 2 / 16 := by
        field_simp; ring
      rw [this]
      have : 0 < b1lo * η * d0 ^ 2 := by positivity
      linarith
    e7 := by
      have : (1 - ε1) / η = (1 - η * d0 / 4) / η := rfl
      linarith
    e8 := by
      have : c1 + w - bM = X + w := by linarith
      rw [this]; linarith
    e9 := by
      rw [hc1bM, hwdef]
      have : b1lo * (9 * b1hi * η * X ^ 2 / b1lo) / 2 = 9 / 2 * (b1hi * η * X ^ 2) := by
        field_simp; try ring
      rw [this]
      have : 0 < b1hi * η * X ^ 2 := by positivity
      nlinarith
    e10 := by
      have : c1 + w - bM = X + w := by linarith
      rw [this, mul_min_of_nonneg _ _ (by nlinarith : (0 : ℝ) ≤ (1 - α) * b1lo)]
      refine lt_min ?_ he10b
      have : D.hi - (c1 + w) = D.hi - (θc + ε0 + w) := by rw [hc1]
      rw [this]; exact he10a }
  obtain ⟨b, s, t, r, m, HC, hC, hJ, hJr, hm, hmt, hmt', hsc0, hc1t⟩ := params4_exist Hex
  exact t4_structure (c0 := c0) (c1 := c1) (κ := κ) HC hα0 hα1 hC hJ hJr hm hmt hmt' hsc0
    (by linarith) (by linarith) hc1t hκη
    (fun θ hθ => by
      obtain ⟨d, hd, hD⟩ := hder θ ⟨hθ.1, by linarith [hθ.2]⟩
        (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
      exact ⟨d, by linarith, hD⟩)
    (fun θ hθ => by
      obtain ⟨d, hd, hD⟩ := hder θ ⟨by linarith [hθ.1], hθ.2⟩
        (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1])
      exact ⟨d, by linarith, hD⟩)
    hlipR Q U hopt

end SMInfra

open CHMSPricing.SpmMatroid StratMisrep in
theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (n k : ℕ) (hk : 0 < k) (hkn : k < n)
    (b1lo b1hi b2 : ℝ) (hA : StratMisrep.Assumption1 D b1lo b1hi b2) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (θc : ℝ) (hθc : StratMisrep.IsCutoff D n k θc) :
    ∃ Z : ℕ, ∀ z ≥ Z, ∀ Q U : ℝ → ℝ, StratMisrep.IsOptimal D η α (z * n) (z * k) Q U →
      ∃ θ1 θ2 θ3 : ℝ, D.lo ≤ θ1 ∧ θ1 < θc ∧ θc < θ2 ∧ θ2 ≤ θ3 ∧ θ3 ≤ D.hi ∧
        StratMisrep.NoTension D η (z * n) (z * k) Q U D.lo θ1 ∧ StratMisrep.NoTension D η (z * n) (z * k) Q U θ3 D.hi ∧
        StratMisrep.NoEffort D η (z * n) (z * k) Q U θ1 θ2 ∧ StratMisrep.Efficient D η (z * n) (z * k) Q U θ2 θ3 :=
  SMInfra.theorem_4_main D η hη n k hk hkn b1lo b1hi b2 hA α hα θc hθc
