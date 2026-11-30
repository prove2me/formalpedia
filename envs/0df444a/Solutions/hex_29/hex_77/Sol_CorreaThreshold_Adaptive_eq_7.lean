-- Prove2me | solution 1 for CorreaThreshold.Adaptive.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T14:14:12.869239+00:00
-- url     : https://prove2.me/submissions/f3a536ed-367c-45d9-b269-16fe6fd6d9b7

import Mathlib
import Definitions.hex_d5.hex_0b.Def_CorreaThreshold_Adaptive_Setting

open MeasureTheory ProbabilityTheory Set Filter Topology
open CorreaThreshold.Adaptive

private lemma eq7_finv_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p < 1) : {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x}.Nonempty := by
  have hev : ∀ᶠ x in atTop, p < cdf μ x :=
    (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp)
  obtain ⟨x, hx⟩ := (hev.and (eventually_ge_atTop 0)).exists
  exact ⟨x, hx.2, hx.1.le⟩

private lemma eq7_finv_nonneg (μ : Measure ℝ) (p : ℝ) : 0 ≤ Finv μ p := by
  unfold Finv
  by_cases h : {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x}.Nonempty
  · exact le_csInf h (fun x hx => hx.1)
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

private lemma eq7_finv_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p < 1) : 0 ≤ Finv μ p ∧ p ≤ cdf μ (Finv μ p) := by
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x}
  have hne : S.Nonempty := eq7_finv_nonempty μ hp
  have hnonneg : 0 ≤ Finv μ p := eq7_finv_nonneg μ p
  refine ⟨hnonneg, ?_⟩
  have hrc : ContinuousWithinAt (cdf μ) (Set.Ici (Finv μ p)) (Finv μ p) :=
    (cdf μ).right_continuous _
  have hT : Tendsto (cdf μ) (𝓝[>] (Finv μ p)) (𝓝 (cdf μ (Finv μ p))) :=
    hrc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  apply ge_of_tendsto hT
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
  exact le_trans hs.2 (monotone_cdf μ hsx.le)

private lemma eq7_lt_finv_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p t : ℝ}
    (hp : p < 1) (ht : 0 ≤ t) : t < Finv μ p ↔ cdf μ t < p := by
  constructor
  · intro h
    have hnot := notMem_of_lt_csInf h ⟨0, fun x hx => hx.1⟩
    simp only [Set.mem_ofPred_eq, not_and, not_le] at hnot
    exact hnot ht
  · intro h
    have hle : t ≤ Finv μ p := by
      apply le_csInf (eq7_finv_nonempty μ hp)
      intro s hs
      by_contra! hst
      have := monotone_cdf μ hst.le
      linarith [hs.2]
    rcases hle.eq_or_lt with heq | hlt
    · subst t
      exact ((not_le.mpr h) (eq7_finv_mem μ hp).2).elim
    · exact hlt

private lemma eq7_finv_eq_zero_of_one_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 1 < p) : Finv μ p = 0 := by
  have hS : {x : ℝ | 0 ≤ x ∧ p ≤ cdf μ x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hx⟩
    exact (not_le.mpr (lt_of_le_of_lt (cdf_le_one μ x) hp)) hx
  simp [Finv, hS]

private lemma eq7_measurable_finv (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (Finv μ) := by
  apply measurable_of_Ioi
  intro t
  by_cases ht : 0 ≤ t
  · have hset : Finv μ ⁻¹' Ioi t =
        (Ioi (cdf μ t) ∩ Iio 1) ∪ (if t < Finv μ 1 then {1} else ∅) := by
      ext p
      by_cases hp : t < Finv μ 1
      · simp only [hp, if_true]
        rcases lt_trichotomy p 1 with hp1 | hp1 | hp1
        · simp [Set.mem_preimage, mem_Ioi, eq7_lt_finv_iff μ hp1 ht, hp1, hp1.ne]
        · subst p
          simp [Set.mem_preimage, mem_Ioi, hp]
        · simp [Set.mem_preimage, mem_Ioi, eq7_finv_eq_zero_of_one_lt μ hp1,
            (show ¬ p < 1 by linarith), hp1.ne', (not_lt_of_ge ht)]
      · simp only [hp, if_false]
        rcases lt_trichotomy p 1 with hp1 | hp1 | hp1
        · simp [Set.mem_preimage, mem_Ioi, eq7_lt_finv_iff μ hp1 ht, hp1]
        · subst p
          simp [Set.mem_preimage, mem_Ioi, hp]
        · simp [Set.mem_preimage, mem_Ioi, eq7_finv_eq_zero_of_one_lt μ hp1,
            (show ¬ p < 1 by linarith), (not_lt_of_ge ht)]
    rw [hset]
    exact (measurableSet_Ioi.inter measurableSet_Iio).union
      (by split_ifs <;> measurability)
  · have hset : Finv μ ⁻¹' Ioi t = Set.univ := by
      apply eq_univ_of_forall
      intro p
      exact (not_le.mp ht).trans_le (eq7_finv_nonneg μ p)
    rw [hset]
    exact MeasurableSet.univ

/-! ### Step 1: layer-cake formula for `E max`. -/

private lemma eq7_measurable_maxV {n : ℕ} [NeZero n] :
    Measurable (fun x : Fin n → ℝ => SamuelCahnProphet.IID.maxV x) := by
  have : (fun x : Fin n → ℝ => SamuelCahnProphet.IID.maxV x) =
      Finset.univ.sup' Finset.univ_nonempty (fun i (x : Fin n → ℝ) => x i) := by
    funext x
    simp [SamuelCahnProphet.IID.maxV, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun i _ => measurable_pi_apply i)

private lemma eq7_step1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    {n : ℕ} [NeZero n] :
    SamuelCahnProphet.IID.Emax μ n = ∫⁻ t in Ioi 0, ENNReal.ofReal (1 - cdf μ t ^ n) := by
  unfold SamuelCahnProphet.IID.Emax SamuelCahnProphet.IID.iidLaw
  have hm := eq7_measurable_maxV (n := n)
  have hnn : 0 ≤ᵐ[Measure.pi (fun _ : Fin n => μ)]
      (fun x => SamuelCahnProphet.IID.maxV x) := by
    have h0 : Measure.pi (fun _ : Fin n => μ) (Set.pi univ (fun _ => Iio 0)) = 0 := by
      rw [Measure.pi_pi]
      simp [hμ, NeZero.ne n]
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null ?_ h0
    intro x hx
    simp only [mem_ofPred_eq, Pi.zero_apply, not_le] at hx
    intro i _
    exact lt_of_le_of_lt (Finset.le_sup' x (Finset.mem_univ i)) hx
  rw [lintegral_eq_lintegral_meas_lt _ hnn hm.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  have hset : {x : Fin n → ℝ | t < SamuelCahnProphet.IID.maxV x} =
      (Set.pi univ (fun _ => Iic t))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_pi, mem_univ, mem_Iic, true_implies,
      not_forall, not_le, SamuelCahnProphet.IID.maxV, Finset.lt_sup'_iff, Finset.mem_univ,
      true_and]
  rw [hset, prob_compl_eq_one_sub (MeasurableSet.univ_pi (fun _ => measurableSet_Iic)),
    Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ofReal_cdf, ← ENNReal.ofReal_pow (cdf_nonneg μ t), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg (cdf_nonneg μ t) n)]

/-! ### Step 2: the `F⁻¹(z^{1/n})` representation. -/

private lemma eq7_rpow_iff {a z : ℝ} {n : ℕ} (hn : n ≠ 0) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    a < z ^ ((1 : ℝ) / n) ↔ a ^ n < z := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [one_div, Real.lt_rpow_inv_iff_of_pos ha hz hnpos, Real.rpow_natCast]

private lemma eq7_step2 (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] :
    ∫⁻ z in Ioo 0 1, ENNReal.ofReal (Finv μ (z ^ ((1 : ℝ) / n))) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (1 - cdf μ t ^ n) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hexp : (0 : ℝ) < 1 / n := div_pos one_pos hnpos
  have hmeas : Measurable (fun z : ℝ => Finv μ (z ^ ((1 : ℝ) / n))) :=
    (eq7_measurable_finv μ).comp (measurable_id.pow_const _)
  rw [lintegral_eq_lintegral_meas_lt _
    (Eventually.of_forall (fun z => eq7_finv_nonneg μ _)) hmeas.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  have hc0 : 0 ≤ cdf μ t := cdf_nonneg μ t
  have hcn : 0 ≤ cdf μ t ^ n := pow_nonneg hc0 n
  have hset : {z : ℝ | t < Finv μ (z ^ ((1 : ℝ) / n))} ∩ Ioo 0 1 = Ioo (cdf μ t ^ n) 1 := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨h, hz0, hz1⟩
      have hlt : z ^ ((1 : ℝ) / n) < 1 := Real.rpow_lt_one hz0.le hz1 hexp
      rw [eq7_lt_finv_iff μ hlt ht0, eq7_rpow_iff hn hc0 hz0.le] at h
      exact ⟨h, hz1⟩
    · rintro ⟨h, hz1⟩
      have hz0 : 0 < z := lt_of_le_of_lt hcn h
      have hlt : z ^ ((1 : ℝ) / n) < 1 := Real.rpow_lt_one hz0.le hz1 hexp
      refine ⟨?_, hz0, hz1⟩
      rw [eq7_lt_finv_iff μ hlt ht0, eq7_rpow_iff hn hc0 hz0.le]
      exact h
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hmeas), hset, Real.volume_Ioo]

/-! ### Step 3: the density `n (1-q)^{n-1}` representation. -/

private lemma eq7_lintegral_deriv {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable a b)]
  · exact (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hf0 x (Ioc_subset_Icc_self hx)

private lemma eq7_step3 (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] :
    ∫⁻ q in Ioo 0 1, ENNReal.ofReal (n * (1 - q) ^ (n - 1)) * ENNReal.ofReal (Finv μ (1 - q)) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (1 - cdf μ t ^ n) := by
  have hdm : Measurable (fun q : ℝ => ENNReal.ofReal (n * (1 - q) ^ (n - 1))) := by
    fun_prop
  have hgm : Measurable (fun q : ℝ => Finv μ (1 - q)) :=
    (eq7_measurable_finv μ).comp (measurable_const.sub measurable_id)
  have h1 : ∫⁻ q in Ioo 0 1, ENNReal.ofReal (n * (1 - q) ^ (n - 1)) *
        ENNReal.ofReal (Finv μ (1 - q)) =
      ∫⁻ q, ENNReal.ofReal (Finv μ (1 - q)) ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun q : ℝ => ENNReal.ofReal (n * (1 - q) ^ (n - 1)))) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hdm hgm.ennreal_ofReal]
    rfl
  rw [h1, lintegral_eq_lintegral_meas_lt _
    (Eventually.of_forall (fun q => eq7_finv_nonneg μ _)) hgm.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  have hc0 : 0 ≤ cdf μ t := cdf_nonneg μ t
  have hc1 : cdf μ t ≤ 1 := cdf_le_one μ t
  have hset : {q : ℝ | t < Finv μ (1 - q)} ∩ Ioo 0 1 = Ioo 0 (1 - cdf μ t) := by
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨h, hq0, hq1⟩
      rw [eq7_lt_finv_iff μ (by linarith) ht0] at h
      exact ⟨hq0, by linarith⟩
    · rintro ⟨hq0, hq1⟩
      refine ⟨?_, hq0, by linarith⟩
      rw [eq7_lt_finv_iff μ (by linarith) ht0]
      linarith
  have hS : MeasurableSet {q : ℝ | t < Finv μ (1 - q)} := measurableSet_lt measurable_const hgm
  rw [withDensity_apply _ hS, Measure.restrict_restrict hS, hset,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun q : ℝ => -(1 - q) ^ n)
      ((n : ℝ) * (1 - x) ^ (n - 1)) x := by
    intro x
    have := (((hasDerivAt_id' x).const_sub 1).pow n).neg
    refine this.congr_deriv ?_
    ring
  rw [eq7_lintegral_deriv (F := fun q : ℝ => -(1 - q) ^ n) (by linarith) hderiv (by fun_prop)]
  · congr 1
    ring
  · intro x hx
    have : 0 ≤ 1 - x := by linarith [hx.2]
    positivity

/-! ### Step 4: Tonelli on the triangle `0 < θ ≤ q < 1`. -/

private lemma eq7_psi_integral {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ q in Ico θ 1, ENNReal.ofReal (n * psi n q) =
      ENNReal.ofReal (n * (1 - θ) ^ (n - 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun q : ℝ => -((n : ℝ) * (1 - q) ^ (n - 1)))
      ((n : ℝ) * psi n x) x := by
    intro x
    have := ((((hasDerivAt_id' x).const_sub 1).pow (n - 1)).const_mul (n : ℝ)).neg
    refine this.congr_deriv ?_
    simp only [psi]
    rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [eq7_lintegral_deriv (F := fun q : ℝ => -((n : ℝ) * (1 - q) ^ (n - 1))) hθ.2.le hderiv
    (by simp only [psi]; fun_prop)]
  · congr 1
    simp [zero_pow (show n - 1 ≠ 0 by omega)]
  · intro x hx
    simp only [psi]
    have h1 : 0 ≤ 1 - x := by linarith [hx.2]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (pow_nonneg h1 _))

private lemma eq7_step4 (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ q in Ioo 0 1, ENNReal.ofReal (n * psi n q) * Rq μ q =
      ∫⁻ q in Ioo 0 1, ENNReal.ofReal (n * (1 - q) ^ (n - 1)) *
        ENNReal.ofReal (Finv μ (1 - q)) := by
  have ham : Measurable (fun q : ℝ => ENNReal.ofReal (n * psi n q)) := by
    simp only [psi]; fun_prop
  have hbm : Measurable (fun θ : ℝ => ENNReal.ofReal (Finv μ (1 - θ))) :=
    ((eq7_measurable_finv μ).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 ≤ p.1}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)))
  let g : ℝ × ℝ → ENNReal := fun p =>
    ENNReal.ofReal (n * psi n p.1) * ENNReal.ofReal (Finv μ (1 - p.2))
  have hg : Measurable g := (ham.comp measurable_fst).mul (hbm.comp measurable_snd)
  have hL : ∫⁻ q in Ioo 0 1, ENNReal.ofReal (n * psi n q) * Rq μ q =
      ∫⁻ q, ∫⁻ θ, S.indicator g (q, θ) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro q
    by_cases hq : q ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hq, Rq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro θ
      by_cases hθ : θ ∈ Ioc 0 q
      · rw [indicator_of_mem hθ,
          indicator_of_mem (show (q, θ) ∈ S from ⟨hq.1, hq.2, hθ.1, hθ.2⟩)]
      · rw [indicator_of_notMem hθ,
          indicator_of_notMem (fun h : (q, θ) ∈ S => hθ ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [indicator_of_notMem hq]
      have : ∀ θ, S.indicator g (q, θ) = 0 :=
        fun θ => indicator_of_notMem (fun h : (q, θ) ∈ S => hq ⟨h.1, h.2.1⟩) _
      simp [this]
  rw [hL, lintegral_lintegral_swap (f := fun q θ => S.indicator g (q, θ))
    (hg.indicator hS).aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro θ
  by_cases hθ : θ ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hθ]
    have : ∀ q, S.indicator g (q, θ) =
        (Ico θ 1).indicator (fun q => ENNReal.ofReal (n * psi n q) *
          ENNReal.ofReal (Finv μ (1 - θ))) q := by
      intro q
      by_cases hq : q ∈ Ico θ 1
      · rw [indicator_of_mem hq, indicator_of_mem
          (show (q, θ) ∈ S from ⟨lt_of_lt_of_le hθ.1 hq.1, hq.2, hθ.1, hq.1⟩)]
      · rw [indicator_of_notMem hq,
          indicator_of_notMem (fun h : (q, θ) ∈ S => hq ⟨h.2.2.2, h.2.1⟩)]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Ico, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      eq7_psi_integral hn hθ]
  · rw [indicator_of_notMem hθ]
    have : ∀ q, S.indicator g (q, θ) = 0 :=
      fun q => indicator_of_notMem
        (fun h : (q, θ) ∈ S => hθ ⟨h.2.2.1, lt_of_le_of_lt h.2.2.2 h.2.1⟩) _
    simp [this]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    SamuelCahnProphet.IID.Emax μ n = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (1 - cdf μ t ^ n) ∧
      SamuelCahnProphet.IID.Emax μ n =
        ∫⁻ z in Set.Ioo 0 1, ENNReal.ofReal (Finv μ (z ^ ((1 : ℝ) / n))) ∧
      SamuelCahnProphet.IID.Emax μ n =
        ∫⁻ q in Set.Ioo 0 1, ENNReal.ofReal (n * (1 - q) ^ (n - 1)) * ENNReal.ofReal (Finv μ (1 - q)) ∧
      SamuelCahnProphet.IID.Emax μ n =
        ∫⁻ q in Set.Ioo 0 1, ENNReal.ofReal (n * psi n q) * Rq μ q := by
  have h1 := eq7_step1 μ hμ (n := n)
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1, eq7_step2]
  · rw [h1, eq7_step3]
  · rw [h1, eq7_step4 μ hn, eq7_step3]
