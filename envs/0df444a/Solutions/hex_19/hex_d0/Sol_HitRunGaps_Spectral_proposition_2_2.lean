-- Prove2me | solution 1 for HitRunGaps.Spectral.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:03:00.01868+00:00
-- url     : https://prove2.me/submissions/ca011ab1-d8e6-4407-8ad5-5e44be8f10c8

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert
import Theorems.hex_5d.hex_cd.Thm_HitRunGaps_Spectral_lemma_1_3
import Theorems.hex_c6.hex_f0.Thm_HitRunGaps_Spectral_lemma_B_3

open MeasureTheory ProbabilityTheory HitRunGaps.Spectral SmithHitAndRun.RandomDir Filter
open scoped ENNReal Topology
noncomputable section

namespace KVAux_chord_lemma

variable {n : ℕ}

lemma lineLength_add (K : Set (Space n)) (x θ : Space n) (s : ℝ) :
    lineLength K (x + s • θ) θ = lineLength K x θ := by
  unfold lineLength
  have : {t : ℝ | x + s • θ + t • θ ∈ K} = (fun t => t + s) ⁻¹' {t : ℝ | x + t • θ ∈ K} := by
    ext t; simp [add_smul, add_assoc, add_comm (s • θ)]
  rw [this, measure_preimage_add_right]

lemma lineLength_lt_top {K : Set (Space n)} (hbdd : Bornology.IsBounded K)
    (x : Space n) {θ : Space n} (hθ : ‖θ‖ = 1) : lineLength K x θ < ⊤ := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  apply Bornology.IsBounded.measure_lt_top
  refine (Metric.isBounded_closedBall (x := (0:ℝ)) (r := R + ‖x‖)).subset ?_
  intro t ht
  have h1 := hR ht
  simp only [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  have : ‖t • θ‖ ≤ ‖x + t • θ‖ + ‖x‖ := by
    have := norm_sub_le (x + t • θ) x
    simpa using this
  rw [norm_smul, hθ, mul_one] at this
  simpa [Real.norm_eq_abs] using (by linarith : ‖t‖ ≤ R + ‖x‖)

lemma lineLength_pos {K : Set (Space n)} (hopen : IsOpen K) {x : Space n} (hx : x ∈ K)
    (θ : Space n) : 0 < lineLength K x θ := by
  apply IsOpen.measure_pos
  · exact hopen.preimage (by fun_prop)
  · exact ⟨0, by simpa using hx⟩

lemma measurableSet_line {K : Set (Space n)} (hK : MeasurableSet K) (x θ : Space n) :
    MeasurableSet {t : ℝ | x + t • θ ∈ K} :=
  (by fun_prop : Measurable fun t : ℝ => x + t • θ) hK

lemma lineUniform_univ {K : Set (Space n)} (x θ : Space n) :
    lineUniform K x θ Set.univ = (lineLength K x θ)⁻¹ * lineLength K x θ := by
  rw [lineUniform, Measure.smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
  rfl

lemma lineUniform_univ_le {K : Set (Space n)} (hK : MeasurableSet K) (x θ : Space n) :
    lineUniform K x θ Set.univ ≤ 1 := by
  rw [lineUniform_univ]
  exact ENNReal.inv_mul_le_one _

lemma lineUniform_univ_eq {K : Set (Space n)} (hK : MeasurableSet K) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) {x : Space n} (hx : x ∈ K) {θ : Space n} (hθ : ‖θ‖ = 1) :
    lineUniform K x θ Set.univ = 1 := by
  rw [lineUniform_univ]
  exact ENNReal.inv_mul_cancel (lineLength_pos hopen hx θ).ne' (lineLength_lt_top hbdd x hθ).ne

lemma lintegral_lineUniform (K : Set (Space n)) (x θ : Space n) {h : Space n → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, h y ∂lineUniform K x θ =
      (lineLength K x θ)⁻¹ * ∫⁻ t in {t : ℝ | x + t • θ ∈ K}, h (x + t • θ) := by
  rw [lineUniform, lintegral_smul_measure, lintegral_map hh (by fun_prop), smul_eq_mul]

lemma integral_lineUniform (K : Set (Space n)) (x θ : Space n) {h : Space n → ℝ}
    (hh : Continuous h) :
    ∫ y, h y ∂lineUniform K x θ =
      ((lineLength K x θ)⁻¹).toReal * ∫ t in {t : ℝ | x + t • θ ∈ K}, h (x + t • θ) := by
  rw [lineUniform, integral_smul_measure, smul_eq_mul]
  congr 1
  exact integral_map (by fun_prop : Measurable fun t : ℝ => x + t • θ).aemeasurable
    hh.aestronglyMeasurable

def chordKernel (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    ProbabilityTheory.Kernel (Space n) (Space n) :=
  (lineKernel K hK).comap (fun x => (x, θ)) (by fun_prop)

lemma chordKernel_apply (K : Set (Space n)) (hK : MeasurableSet K) (θ x : Space n) :
    chordKernel K hK θ x = lineUniform K x θ := rfl

instance (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    ProbabilityTheory.IsFiniteKernel (chordKernel K hK θ) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x => lineUniform_univ_le hK x θ⟩⟩

lemma measurable_lineLength (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    Measurable fun x : Space n => lineLength K x θ := by
  have hS : MeasurableSet {p : Space n × ℝ | p.1 + p.2 • θ ∈ K} :=
    (by fun_prop : Measurable fun p : Space n × ℝ => p.1 + p.2 • θ) hK
  exact measurable_measure_prodMk_left hS

lemma volume_pos_lt_top {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hne : K.Nonempty) : 0 < volume K ∧ volume K < ⊤ :=
  ⟨hopen.measure_pos volume hne, hbdd.measure_lt_top⟩

lemma isProb_uniform {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hne : K.Nonempty) : IsProbabilityMeasure (uniform K) := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul]
  obtain ⟨h1, h2⟩ := volume_pos_lt_top hopen hbdd hne
  exact ENNReal.inv_mul_cancel h1.ne' h2.ne

instance isFinite_uniform (K : Set (Space n)) : IsFiniteMeasure (uniform K) := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

lemma uniform_compl (K : Set (Space n)) (hK : MeasurableSet K) : uniform K Kᶜ = 0 := by
  rw [uniform, Measure.smul_apply, Measure.restrict_apply hK.compl]
  simp

lemma ae_uniform_mem (K : Set (Space n)) (hK : MeasurableSet K) : ∀ᵐ x ∂uniform K, x ∈ K := by
  rw [ae_iff]
  exact uniform_compl K hK

def W (K : Set (Space n)) (θ : Space n) (q : ℝ × Space n) : ℝ≥0∞ :=
  (volume K)⁻¹ * K.indicator 1 q.2 * K.indicator 1 (q.2 + q.1 • θ) * (lineLength K q.2 θ)⁻¹

lemma measurable_W (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    Measurable (W K θ) := by
  unfold W
  have h1 : Measurable fun q : ℝ × Space n => K.indicator (1 : Space n → ℝ≥0∞) q.2 :=
    (measurable_const.indicator hK).comp measurable_snd
  have h2 : Measurable fun q : ℝ × Space n => K.indicator (1 : Space n → ℝ≥0∞) (q.2 + q.1 • θ) :=
    (measurable_const.indicator hK).comp (by fun_prop)
  have h3 : Measurable fun q : ℝ × Space n => (lineLength K q.2 θ)⁻¹ :=
    ((measurable_lineLength K hK θ).comp measurable_snd).inv
  exact ((measurable_const.mul h1).mul h2).mul h3

lemma lintegral_compProd_eq (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n)
    {H : Space n × Space n → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H p ∂(uniform K ⊗ₘ chordKernel K hK θ) =
      ∫⁻ q : ℝ × Space n, W K θ q * H (q.2, q.2 + q.1 • θ) := by
  rw [Measure.lintegral_compProd hH]
  rw [Measure.volume_eq_prod, lintegral_prod_symm (fun q : ℝ × Space n => W K θ q * H (q.2, q.2 + q.1 • θ))
    (((measurable_W K hK θ).mul (hH.comp (by fun_prop))).aemeasurable)]
  rw [uniform, lintegral_smul_measure, smul_eq_mul, ← lintegral_indicator hK,
    ← lintegral_const_mul _ ((Measurable.lintegral_kernel_prod_right' hH).indicator hK)]
  apply lintegral_congr
  intro x
  simp only [chordKernel_apply]
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, lintegral_lineUniform K x θ (h := fun y => H (x, y)) (hH.comp (by fun_prop)),
      ← lintegral_indicator (measurableSet_line hK x θ), ← lintegral_const_mul,
      ← lintegral_const_mul]
    · apply lintegral_congr
      intro t
      by_cases ht : x + t • θ ∈ K
      · simp [W, hx, ht, Set.indicator_of_mem, mul_assoc]
      · have ht' : t ∉ {t : ℝ | x + t • θ ∈ K} := ht
        simp [W, ht, Set.indicator_of_notMem ht']
    · exact measurable_const.mul
        ((hH.comp (by fun_prop)).indicator (measurableSet_line hK x θ))
    · exact (hH.comp (by fun_prop)).indicator (measurableSet_line hK x θ)
  · simp [W, hx]

lemma shear_mp (θ : Space n) :
    MeasurePreserving (fun q : ℝ × Space n => (-q.1, q.2 + q.1 • θ))
      (volume : Measure (ℝ × Space n)) volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).skew_product
    (g := fun t (x : Space n) => x + t • θ) (by fun_prop)
    (Filter.Eventually.of_forall fun t => map_add_right_eq_self _ _)

lemma W_shear (K : Set (Space n)) (θ : Space n) (q : ℝ × Space n) :
    W K θ (-q.1, q.2 + q.1 • θ) = W K θ q := by
  unfold W
  simp only
  rw [lineLength_add, neg_smul, add_neg_cancel_right]
  ring

lemma lintegral_swap (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n)
    {H : Space n × Space n → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H p.swap ∂(uniform K ⊗ₘ chordKernel K hK θ) =
      ∫⁻ p, H p ∂(uniform K ⊗ₘ chordKernel K hK θ) := by
  rw [lintegral_compProd_eq K hK θ (H := fun p => H p.swap) (hH.comp measurable_swap),
    lintegral_compProd_eq K hK θ hH]
  have hΦ : Measurable fun q : ℝ × Space n => W K θ q * H (q.2, q.2 + q.1 • θ) :=
    (measurable_W K hK θ).mul (hH.comp (by fun_prop))
  rw [← (shear_mp θ).lintegral_comp hΦ]
  apply lintegral_congr
  intro q
  simp only [Prod.swap_prod_mk]
  rw [W_shear, neg_smul, add_neg_cancel_right]

lemma map_swap (K : Set (Space n)) (hK : MeasurableSet K) (θ : Space n) :
    (uniform K ⊗ₘ chordKernel K hK θ).map Prod.swap = uniform K ⊗ₘ chordKernel K hK θ := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, ← lintegral_indicator_one (measurable_swap hs),
    ← lintegral_indicator_one hs]
  exact lintegral_swap K hK θ ((measurable_const.indicator hs))

lemma map_fst (K : Set (Space n)) (hK : MeasurableSet K) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) {θ : Space n} (hθ : ‖θ‖ = 1) :
    (uniform K ⊗ₘ chordKernel K hK θ).map Prod.fst = uniform K := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, ← Set.prod_univ,
    Measure.compProd_apply_prod hs MeasurableSet.univ]
  rw [setLIntegral_congr_fun_ae hs (g := fun _ => 1)]
  · simp
  · filter_upwards [ae_uniform_mem K hK] with x hx _
    exact lineUniform_univ_eq hK hopen hbdd hx hθ

lemma map_snd (K : Set (Space n)) (hK : MeasurableSet K) (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) {θ : Space n} (hθ : ‖θ‖ = 1) :
    (uniform K ⊗ₘ chordKernel K hK θ).map Prod.snd = uniform K := by
  conv_lhs => rw [← map_swap K hK θ]
  rw [Measure.map_map measurable_snd measurable_swap]
  exact map_fst K hK hopen hbdd hθ

lemma isBounded_line {K : Set (Space n)} (hbdd : Bornology.IsBounded K)
    (x : Space n) {θ : Space n} (hθ : ‖θ‖ = 1) :
    Bornology.IsBounded {t : ℝ | x + t • θ ∈ K} := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0:ℝ)) (r := R + ‖x‖)).subset ?_
  intro t ht
  have h1 := hR ht
  simp only [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  have : ‖t • θ‖ ≤ ‖x + t • θ‖ + ‖x‖ := by
    have := norm_sub_le (x + t • θ) x
    simpa using this
  rw [norm_smul, hθ, mul_one] at this
  simpa [Real.norm_eq_abs] using (by linarith : ‖t‖ ≤ R + ‖x‖)

lemma chord_integral_zero {K : Set (Space n)} (hbdd : Bornology.IsBounded K)
    (x : Space n) {θ : Space n} (hθ : ‖θ‖ = 1) {φ : Space n → ℝ}
    (hφ : HunterPDE.Shared.IsTestFunction K φ) :
    ∫ y, fderiv ℝ φ y θ ∂lineUniform K x θ = 0 := by
  obtain ⟨hφs, hφc, hφK⟩ := hφ
  have hdiff : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hgc : Continuous fun y => fderiv ℝ φ y θ :=
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero : ∀ y, y ∉ K → φ y = 0 ∧ fderiv ℝ φ y θ = 0 := by
    intro y hy
    have hy' : y ∉ tsupport φ := fun h => hy (hφK h)
    refine ⟨image_eq_zero_of_notMem_tsupport hy', ?_⟩
    have : y ∉ Function.support (fderiv ℝ φ) := fun h => hy' (support_fderiv_subset ℝ h)
    rw [Function.notMem_support] at this
    simp [this]
  rw [integral_lineUniform K x θ hgc]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := {t : ℝ | x + t • θ ∈ K})
    (f := fun t => fderiv ℝ φ (x + t • θ) θ) (fun t ht => (hzero _ ht).2)]
  have hcomp : IsCompact (closure {t : ℝ | x + t • θ ∈ K}) :=
    (isBounded_line hbdd x hθ).isCompact_closure
  have hout : ∀ t ∉ closure {t : ℝ | x + t • θ ∈ K}, x + t • θ ∉ K :=
    fun t ht h => ht (subset_closure h)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (x + t • θ)) (fderiv ℝ φ (x + t • θ) θ) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • θ) θ t := by
      simpa using ((hasDerivAt_id t).smul_const θ).const_add x
    exact (hdiff (x + t • θ)).hasFDerivAt.comp_hasDerivAt t h1
  rw [integral_eq_zero_of_hasDerivAt_of_integrable hderiv, mul_zero]
  · exact (hgc.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hcomp fun t ht => (hzero _ (hout t ht)).2)
  · exact (hφs.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hcomp fun t ht => (hzero _ (hout t ht)).1)

lemma enorm_rpow_two (r : ℝ) : ‖r‖ₑ ^ (2:ℝ) = ENNReal.ofReal (r ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]

lemma sq_rpow_half (a b : ℝ≥0∞) : (a ^ (1/2:ℝ) * b ^ (1/2:ℝ)) ^ 2 = a * b := by
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

open HitRunGaps.Spectral HitRunGaps.Spectral.KV

set_option maxHeartbeats 1000000 in
theorem chord_sharp {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {θ : Space n} (hθ : ‖θ‖ = 1) (f : Space n → ℝ) (hfm : Measurable f)
    (hf : MemLp f 2 (uniform K)) (φ : Space n → ℝ)
    (hφ : HunterPDE.Shared.IsTestFunction K φ) :
    ENNReal.ofReal ((∫ x, f x * fderiv ℝ φ x θ ∂uniform K) ^ 2) ≤
      chordForm K θ f * ENNReal.ofReal (∫ x, (fderiv ℝ φ x θ) ^ 2 ∂uniform K) := by
  have hK : MeasurableSet K := hopen.measurableSet
  have : IsProbabilityMeasure (uniform K) := KVAux_chord_lemma.isProb_uniform hopen hbdd hne
  set g : Space n → ℝ := fun x => fderiv ℝ φ x θ with hg_def
  have hgc : Continuous g := (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgm : Measurable g := hgc.measurable
  obtain ⟨C, hC⟩ := (hφ.2.1.fderiv_apply (𝕜 := ℝ) θ).exists_bound_of_continuous hgc
  set κ := KVAux_chord_lemma.chordKernel K hK θ
  set ν := uniform K ⊗ₘ κ with hν
  have hfst : ν.map Prod.fst = uniform K := KVAux_chord_lemma.map_fst K hK hopen hbdd hθ
  have hswap : ν.map Prod.swap = ν := KVAux_chord_lemma.map_swap K hK θ
  have hf1 : Integrable f (uniform K) := hf.integrable one_le_two
  have hfg : Integrable (fun x => f x * g x) (uniform K) := by
    have := hf1.bdd_mul hgm.aestronglyMeasurable (Filter.Eventually.of_forall hC)
    simpa [mul_comm] using this
  have i11 : Integrable (fun p : Space n × Space n => f p.1 * g p.1) ν := by
    have : Integrable (fun x => f x * g x) (ν.map Prod.fst) := by rw [hfst]; exact hfg
    exact this.comp_measurable measurable_fst
  have if1 : Integrable (fun p : Space n × Space n => f p.1) ν := by
    have : Integrable f (ν.map Prod.fst) := by rw [hfst]; exact hf1
    exact this.comp_measurable measurable_fst
  have i12 : Integrable (fun p : Space n × Space n => f p.1 * g p.2) ν := by
    have := if1.bdd_mul (hgm.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC p.2)
    simpa [mul_comm] using this
  have i21 : Integrable (fun p : Space n × Space n => f p.2 * g p.1) ν := by
    have : Integrable (fun p : Space n × Space n => f p.1 * g p.2) (ν.map Prod.swap) := by
      rw [hswap]; exact i12
    exact this.comp_measurable measurable_swap
  have hZ : ∫ p, f p.2 * g p.1 ∂ν = 0 := by
    have h1 : ∫ p, f p.2 * g p.1 ∂ν = ∫ p, f p.1 * g p.2 ∂(ν.map Prod.swap) := by
      rw [integral_map (f := fun p : Space n × Space n => f p.1 * g p.2)
        measurable_swap.aemeasurable
        (by fun_prop : Measurable fun p : Space n × Space n => f p.1 * g p.2).aestronglyMeasurable]
      rfl
    rw [h1, hswap, hν, Measure.integral_compProd i12]
    have : ∀ᵐ x ∂uniform K, ∫ y, f x * g y ∂κ x = 0 := by
      filter_upwards with x
      rw [integral_const_mul]
      simp only [κ, KVAux_chord_lemma.chordKernel_apply]
      rw [KVAux_chord_lemma.chord_integral_zero hbdd x hθ hφ, mul_zero]
    rw [integral_congr_ae this, integral_zero]
  have hI : ∫ x, f x * g x ∂uniform K = ∫ p, (f p.1 - f p.2) * g p.1 ∂ν := by
    have h1 : ∫ p, f p.1 * g p.1 ∂ν = ∫ x, f x * g x ∂(ν.map Prod.fst) := by
      rw [integral_map (f := fun x : Space n => f x * g x) measurable_fst.aemeasurable
        (by fun_prop : Measurable fun x : Space n => f x * g x).aestronglyMeasurable]
    rw [hfst] at h1
    rw [← h1]
    have : (fun p : Space n × Space n => (f p.1 - f p.2) * g p.1) =
        fun p => f p.1 * g p.1 - f p.2 * g p.1 := by funext p; ring
    rw [this, integral_sub i11 i21, hZ, sub_zero]

  have hA : ∫⁻ p, ‖f p.1 - f p.2‖ₑ ^ (2:ℝ) ∂ν = 2 * chordForm K θ f := by
    simp_rw [KVAux_chord_lemma.enorm_rpow_two]
    rw [hν, Measure.lintegral_compProd (by fun_prop)]
    rw [chordForm, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rfl
  have hsnd : ν.map Prod.snd = uniform K := KVAux_chord_lemma.map_snd K hK hopen hbdd hθ
  have hνp : IsProbabilityMeasure ν := by
    constructor
    have : (ν.map Prod.fst) Set.univ = 1 := by rw [hfst]; exact measure_univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
  have hfs2 : Integrable (fun p : Space n × Space n => f p.2) ν := by
    have : Integrable f (ν.map Prod.snd) := by rw [hsnd]; exact hf1
    exact this.comp_measurable measurable_snd
  have i22 : Integrable (fun p : Space n × Space n => f p.2 * g p.2) ν := by
    have := hfs2.bdd_mul (hgm.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC p.2)
    simpa [mul_comm] using this
  have hgb : ∀ x, ‖g x‖ ≤ C := hC
  have ig1 : Integrable (fun p : Space n × Space n => g p.1) ν :=
    Integrable.of_bound (hgm.comp measurable_fst).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hgb p.1)
  have ig2 : Integrable (fun p : Space n × Space n => g p.2) ν :=
    Integrable.of_bound (hgm.comp measurable_snd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hgb p.2)
  have igg : ∀ (a b : Space n × Space n → Space n), Measurable a → Measurable b →
      Integrable (fun p => g (a p) * g (b p)) ν := by
    intro a b ha hb
    exact Integrable.of_bound ((hgm.comp ha).mul (hgm.comp hb)).aestronglyMeasurable (C * C)
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul]; exact mul_le_mul (hgb _) (hgb _) (norm_nonneg _)
          ((norm_nonneg (g (a p))).trans (hgb (a p))))

  have hJ' : ∫ p, (f p.1 - f p.2) * g p.2 ∂ν = -∫ p, (f p.1 - f p.2) * g p.1 ∂ν := by
    have h1 : ∫ p, (f p.1 - f p.2) * g p.2 ∂ν =
        ∫ p, (f p.1 - f p.2) * g p.2 ∂(ν.map Prod.swap) := by rw [hswap]
    rw [h1, integral_map measurable_swap.aemeasurable
      (by fun_prop : Measurable fun p : Space n × Space n => (f p.1 - f p.2) * g p.2).aestronglyMeasurable,
      ← integral_neg]
    congr 1; funext p; simp only [Prod.fst_swap, Prod.snd_swap]; ring
  have iA : Integrable (fun p : Space n × Space n => (f p.1 - f p.2) * g p.1) ν := by
    have : (fun p : Space n × Space n => (f p.1 - f p.2) * g p.1) =
        fun p => f p.1 * g p.1 - f p.2 * g p.1 := by funext p; ring
    rw [this]; exact i11.sub i21
  have iB : Integrable (fun p : Space n × Space n => (f p.1 - f p.2) * g p.2) ν := by
    have : (fun p : Space n × Space n => (f p.1 - f p.2) * g p.2) =
        fun p => f p.1 * g p.2 - f p.2 * g p.2 := by funext p; ring
    rw [this]; exact i12.sub i22
  have h2I : ∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) ∂ν = 2 * ∫ x, f x * g x ∂uniform K := by
    have : (fun p : Space n × Space n => (f p.1 - f p.2) * (g p.1 - g p.2)) =
        fun p => (f p.1 - f p.2) * g p.1 - (f p.1 - f p.2) * g p.2 := by funext p; ring
    rw [this, integral_sub iA iB, hJ', hI]; ring
  have hg12 : ∫ p, g p.1 * g p.2 ∂ν = 0 := by
    rw [hν, Measure.integral_compProd (igg Prod.fst Prod.snd measurable_fst measurable_snd)]
    have : ∀ᵐ x ∂uniform K, ∫ y, g x * g y ∂κ x = 0 := by
      filter_upwards with x
      rw [integral_const_mul]
      simp only [κ, KVAux_chord_lemma.chordKernel_apply]
      rw [KVAux_chord_lemma.chord_integral_zero hbdd x hθ hφ, mul_zero]
    rw [integral_congr_ae this, integral_zero]
  have hg11 : ∫ p, g p.1 * g p.1 ∂ν = ∫ x, g x ^ 2 ∂uniform K := by
    rw [← hfst, integral_map measurable_fst.aemeasurable
      (by fun_prop : Measurable fun x : Space n => g x ^ 2).aestronglyMeasurable]
    congr 1; funext p; ring
  have hg22 : ∫ p, g p.2 * g p.2 ∂ν = ∫ x, g x ^ 2 ∂uniform K := by
    rw [← hsnd, integral_map measurable_snd.aemeasurable
      (by fun_prop : Measurable fun x : Space n => g x ^ 2).aestronglyMeasurable]
    congr 1; funext p; ring
  have hGsq : ∫ p, (g p.1 - g p.2) ^ 2 ∂ν = 2 * ∫ x, g x ^ 2 ∂uniform K := by
    have : (fun p : Space n × Space n => (g p.1 - g p.2) ^ 2) =
        fun p => g p.1 * g p.1 + g p.2 * g p.2 - 2 * (g p.1 * g p.2) := by funext p; ring
    have iS : Integrable (fun p : Space n × Space n => g p.1 * g p.1 + g p.2 * g p.2) ν :=
      (igg _ _ measurable_fst measurable_fst).add (igg _ _ measurable_snd measurable_snd)
    have iT : Integrable (fun p : Space n × Space n => 2 * (g p.1 * g p.2)) ν :=
      (igg _ _ measurable_fst measurable_snd).const_mul 2
    rw [this, integral_sub iS iT,
      integral_add (igg _ _ measurable_fst measurable_fst) (igg _ _ measurable_snd measurable_snd),
      integral_const_mul, hg12, hg11, hg22]
    ring
  have hB : ∫⁻ p, ‖g p.1 - g p.2‖ₑ ^ (2:ℝ) ∂ν = 2 * ENNReal.ofReal (∫ x, (fderiv ℝ φ x θ) ^ 2 ∂uniform K) := by
    simp_rw [KVAux_chord_lemma.enorm_rpow_two]
    rw [← ofReal_integral_eq_lintegral_ofReal, hGsq, ENNReal.ofReal_mul (by norm_num)]
    · simp only [ENNReal.ofReal_ofNat]; rfl
    · exact Integrable.of_bound
        ((((hgm.comp measurable_fst).sub (hgm.comp measurable_snd)).pow_const 2).aestronglyMeasurable)
        ((C + C) ^ 2)
        (Filter.Eventually.of_forall fun p => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (add_le_add (hgb _) (hgb _))) 2)
    · exact Filter.Eventually.of_forall fun x => sq_nonneg _
  have hCS : ‖∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) ∂ν‖ₑ ≤
      (∫⁻ p, ‖f p.1 - f p.2‖ₑ ^ (2:ℝ) ∂ν) ^ (1/2:ℝ) *
        (∫⁻ p, ‖g p.1 - g p.2‖ₑ ^ (2:ℝ) ∂ν) ^ (1/2:ℝ) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      (f := fun p : Space n × Space n => ‖f p.1 - f p.2‖ₑ)
      (g := fun p : Space n × Space n => ‖g p.1 - g p.2‖ₑ) (by fun_prop) (by fun_prop)
    simpa [enorm_mul] using this
  have h4 : 4 * ENNReal.ofReal ((∫ x, f x * fderiv ℝ φ x θ ∂uniform K) ^ 2) ≤
      4 * (chordForm K θ f * ENNReal.ofReal (∫ x, (fderiv ℝ φ x θ) ^ 2 ∂uniform K)) := by
    calc 4 * ENNReal.ofReal ((∫ x, f x * fderiv ℝ φ x θ ∂uniform K) ^ 2)
        = ‖∫ p, (f p.1 - f p.2) * (g p.1 - g p.2) ∂ν‖ₑ ^ 2 := by
          rw [h2I, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
            mul_pow, ENNReal.ofReal_mul (by norm_num)]
          norm_num
          rfl
      _ ≤ ((∫⁻ p, ‖f p.1 - f p.2‖ₑ ^ (2:ℝ) ∂ν) ^ (1/2:ℝ) *
          (∫⁻ p, ‖g p.1 - g p.2‖ₑ ^ (2:ℝ) ∂ν) ^ (1/2:ℝ)) ^ 2 := by gcongr
      _ = 4 * (chordForm K θ f * ENNReal.ofReal (∫ x, (fderiv ℝ φ x θ) ^ 2 ∂uniform K)) := by
          rw [KVAux_chord_lemma.sq_rpow_half, hA, hB]; ring
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h4

end KVAux_chord_lemma

namespace KVAux_gap
open HitRunGaps.Spectral HitRunGaps.Spectral.KV

variable {n : ℕ}

lemma vol_ne_zero {K : Set (Space n)} (hopen : IsOpen K) (hne : K.Nonempty) : volume K ≠ 0 :=
  hopen.measure_ne_zero volume hne

lemma vol_ne_top {K : Set (Space n)} (hbdd : Bornology.IsBounded K) : volume K ≠ ⊤ :=
  hbdd.measure_lt_top.ne

lemma isProb {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hne : K.Nonempty) : IsProbabilityMeasure (uniform K) := by
  constructor
  simp only [uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (vol_ne_zero hopen hne) (vol_ne_top hbdd)

lemma inner_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (F G : Lp ℝ 2 μ) :
    inner ℝ F G = ∫ x, F x * G x ∂μ := by
  rw [L2.inner_def]; congr 1; ext x; simp [mul_comm]

lemma norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Lp ℝ 2 μ) :
    ‖F‖ ^ 2 = ∫ x, F x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]; congr 1; ext x; ring

lemma inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Lp ℝ 2 μ) {h : α → ℝ}
    (hh : MemLp h 2 μ) : inner ℝ F hh.toLp = ∫ x, F x * h x ∂μ := by
  rw [inner_eq_integral]; apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx; rw [hx]

lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}
    (hh : MemLp h 2 μ) : ‖hh.toLp‖ ^ 2 = ∫ x, h x ^ 2 ∂μ := by
  rw [norm_sq_eq_integral]; apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx; rw [hx]

lemma test_add {K : Set (Space n)} {φ ψ : Space n → ℝ} (h1 : HunterPDE.Shared.IsTestFunction K φ)
    (h2 : HunterPDE.Shared.IsTestFunction K ψ) : HunterPDE.Shared.IsTestFunction K (φ + ψ) :=
  ⟨h1.1.add h2.1, h1.2.1.add h2.2.1,
    ((closure_mono (Function.support_add _ _)).trans closure_union.subset).trans
      (Set.union_subset h1.2.2 h2.2.2)⟩

lemma test_const_mul {K : Set (Space n)} {φ : Space n → ℝ} (h : HunterPDE.Shared.IsTestFunction K φ)
    (c : ℝ) : HunterPDE.Shared.IsTestFunction K (fun x => c * φ x) :=
  ⟨contDiff_const.mul h.1, HasCompactSupport.mul_left (f := fun _ => c) h.2.1,
    (tsupport_mul_subset_right (f := fun _ => c)).trans h.2.2⟩

lemma test_zero (K : Set (Space n)) : HunterPDE.Shared.IsTestFunction K (0 : Space n → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

lemma test_sum {K : Set (Space n)} {ι : Type*} (s : Finset ι) (φ : ι → Space n → ℝ)
    (h : ∀ i, HunterPDE.Shared.IsTestFunction K (φ i)) :
    HunterPDE.Shared.IsTestFunction K (∑ i ∈ s, φ i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => test_add ha hb) (test_zero K) (fun i _ => h i)

lemma clm_apply_eq_sum (L : Space n →L[ℝ] ℝ) (θ : Space n) :
    L θ = ∑ j, θ j * L (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr θ]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

lemma tendsto_eLpNorm_finsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (F : ℕ → ι → α → ℝ) (hF : ∀ k i, AEStronglyMeasurable (F k i) μ)
    (h : ∀ i, Tendsto (fun k => eLpNorm (F k i) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => ∑ i ∈ s, F k i x) 2 μ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k => ∑ i ∈ s, eLpNorm (F k i) 2 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun i _ => h i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun k => ?_)
  have : (fun x => ∑ i ∈ s, F k i x) = ∑ i ∈ s, F k i := by ext x; simp [Finset.sum_apply]
  rw [this]; exact eLpNorm_sum_le (fun i _ => hF k i) (by norm_num)

lemma tendsto_eLpNorm_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ)
    (F : ℕ → α → ℝ) (h : Tendsto (fun k => eLpNorm (F k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => c * F k x) 2 μ) atTop (𝓝 0) := by
  have : ∀ k, eLpNorm (fun x => c * F k x) 2 μ = ‖c‖ₑ * eLpNorm (F k) 2 μ := fun k => by
    rw [← eLpNorm_const_smul]; rfl
  simp_rw [this]
  simpa using ENNReal.Tendsto.const_mul h (Or.inr enorm_ne_top)

lemma dir_bound {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) (f : Lp ℝ 2 (uniform K))
    (u : Fin n → Fin n → Space n → ℝ) (hum : ∀ i j, StronglyMeasurable (u i j))
    (hu : ∀ i j, MemLp (u i j) 2 (uniform K))
    (φ : ℕ → Fin n → Space n → ℝ) (hφ : ∀ k i, HunterPDE.Shared.IsTestFunction K (φ k i))
    (hlim : ∀ i j, Tendsto (fun k => eLpNorm
      (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x - u i j x) 2 (uniform K)) atTop (𝓝 0))
    {θ : Space n} (hθ : ‖θ‖ = 1) (w : Fin n → ℝ) :
    ENNReal.ofReal ((∫ x, f x * (∑ i, ∑ j, w i * θ j * u i j x) ∂uniform K) ^ 2) ≤
      chordForm K θ f *
        ENNReal.ofReal (∫ x, (∑ i, ∑ j, w i * θ j * u i j x) ^ 2 ∂uniform K) := by
  have := isProb hopen hbdd hne
  set g : Space n → ℝ := fun x => ∑ i, ∑ j, w i * θ j * u i j x with hg
  let ψ : ℕ → Space n → ℝ := fun k => ∑ i, (fun x => w i * φ k i x)
  have hψ : ∀ k, HunterPDE.Shared.IsTestFunction K (ψ k) := fun k =>
    test_sum _ _ (fun i => test_const_mul (hφ k i) (w i))
  let h : ℕ → Space n → ℝ := fun k x => fderiv ℝ (ψ k) x θ
  have hdiff : ∀ k i, Differentiable ℝ (φ k i) := fun k i =>
    (hφ k i).1.differentiable (by simp)
  have hh_eq : ∀ k x, h k x = ∑ i, ∑ j, w i * θ j * HunterPDE.Shared.partialDeriv (φ k i) j x := by
    intro k x
    have hd : HasFDerivAt (ψ k) (∑ i, w i • fderiv ℝ (φ k i) x) x :=
      HasFDerivAt.sum (fun i _ => ((hdiff k i) x).hasFDerivAt.const_mul (w i))
    simp only [h, hd.fderiv, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clm_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [HunterPDE.Shared.partialDeriv]; ring
  have hcontpd : ∀ k i j, Continuous (HunterPDE.Shared.partialDeriv (φ k i) j) := fun k i j =>
    ((hφ k i).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmemh : ∀ k, MemLp (h k) 2 (uniform K) := fun k =>
    Continuous.memLp_of_hasCompactSupport
      (((hψ k).1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (((hψ k).2.1.fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] ℝ => L θ) (by simp))
  have hmemg : MemLp g 2 (uniform K) :=
    memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ => (hu i j).const_mul _))
  have hconvg : Tendsto (fun k => eLpNorm (h k - g) 2 (uniform K)) atTop (𝓝 0) := by
    have : ∀ k, h k - g = fun x => ∑ i, ∑ j,
        w i * θ j * (HunterPDE.Shared.partialDeriv (φ k i) j x - u i j x) := by
      intro k; ext x
      simp only [Pi.sub_apply, hh_eq, g, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [this]
    apply tendsto_eLpNorm_finsum
    · intro k i
      exact (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (((hcontpd k i j).measurable.sub (hum i j).measurable).const_mul _).aestronglyMeasurable)
    · intro i
      apply tendsto_eLpNorm_finsum
      · intro k j
        exact (((hcontpd k i j).measurable.sub (hum i j).measurable).const_mul _).aestronglyMeasurable
      · intro j
        exact tendsto_eLpNorm_const_mul _ _ (hlim i j)
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' h hmemh g hmemg).2 hconvg
  have hin : Tendsto (fun k => inner ℝ f ((hmemh k).toLp)) atTop (𝓝 (inner ℝ f hmemg.toLp)) :=
    tendsto_const_nhds.inner hLp
  have hno : Tendsto (fun k => ‖(hmemh k).toLp‖ ^ 2) atTop (𝓝 (‖hmemg.toLp‖ ^ 2)) :=
    ((continuous_norm.tendsto _).comp hLp).pow 2
  rw [← inner_toLp f hmemg, ← norm_toLp_sq hmemg]
  have hk : ∀ k, ENNReal.ofReal ((inner ℝ f (hmemh k).toLp) ^ 2) ≤
      chordForm K θ f * ENNReal.ofReal (‖(hmemh k).toLp‖ ^ 2) := by
    intro k; rw [inner_toLp, norm_toLp_sq]
    exact KVAux_chord_lemma.chord_sharp hopen hbdd hconv hne hθ f (Lp.stronglyMeasurable f).measurable
      (Lp.memLp f) (ψ k) (hψ k)
  by_cases hG : ‖hmemg.toLp‖ = 0
  · rw [norm_eq_zero.1 hG, inner_zero_right]; simp
  · apply le_of_tendsto_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (hin.pow 2)) ?_ hk
    apply ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp hno)
    left; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

lemma cert_transfer {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (hne : K.Nonempty) {A B : ℝ} (hcert : CertBound K A B) (f : Lp ℝ 2 (uniform K))
    (hf0 : ∫ x, f x ∂uniform K = 0) :
    ∃ u : Fin n → Fin n → Space n → ℝ, (∀ i j, StronglyMeasurable (u i j)) ∧
      (∀ i j, MemLp (u i j) 2 (uniform K)) ∧
      (∃ φ : ℕ → Fin n → Space n → ℝ, (∀ k i, HunterPDE.Shared.IsTestFunction K (φ k i)) ∧
        ∀ i j, Tendsto (fun k => eLpNorm
          (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x - u i j x) 2 (uniform K))
          atTop (𝓝 0)) ∧
      ∫ x, f x ^ 2 ∂uniform K ≤ A * ∫ x, f x * ∑ i, u i i x ∂uniform K ∧
      ∑ i, ∑ j, ∫ x, u i j x ^ 2 ∂uniform K ≤ B * ∫ x, f x * ∑ i, u i i x ∂uniform K ∧
      ∫ x, (∑ i, u i i x) ^ 2 ∂uniform K ≤ ∑ i, ∑ j, ∫ x, u i j x ^ 2 ∂uniform K := by
  have h0 := vol_ne_zero hopen hne
  have ht := vol_ne_top hbdd
  have hcinv : (volume K)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have hμ : volume.restrict K = volume K • uniform K := by
    simp only [uniform]; rw [smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]
  have hcpos : 0 < (volume K).toReal := ENNReal.toReal_pos h0 ht
  have hint : ∀ F : Space n → ℝ, ∫ x, F x ∂volume.restrict K =
      (volume K).toReal * ∫ x, F x ∂uniform K := by
    intro F; rw [hμ, integral_smul_measure, smul_eq_mul]
  have hae : ∀ {p : Space n → Prop}, (∀ᵐ x ∂volume.restrict K, p x) → ∀ᵐ x ∂uniform K, p x :=
    fun h => Measure.ae_smul_measure h _
  have hf' : MemLp f 2 (volume.restrict K) := by rw [hμ]; exact (Lp.memLp f).smul_measure ht
  set F : L2 K := hf'.toLp with hFdef
  have hFae : (F : Space n → ℝ) =ᵐ[volume.restrict K] f := hf'.coeFn_toLp
  have hcent : centered F := by
    unfold centered; rw [integral_congr_ae hFae, hint, hf0, mul_zero]
  obtain ⟨U, ⟨φ, hφ, hlim⟩, h1, h2, h3⟩ := hcert F hcent
  have htr : (tr U : Space n → ℝ) =ᵐ[volume.restrict K] fun x => ∑ i, U i i x := by
    unfold tr; exact Lp.coeFn_fun_finsetSum _ _
  have eF : ‖F‖ ^ 2 = (volume K).toReal * ∫ x, f x ^ 2 ∂uniform K := by
    rw [norm_sq_eq_integral, ← hint]; apply integral_congr_ae
    filter_upwards [hFae] with x hx; rw [hx]
  have eI : inner ℝ F (tr U) = (volume K).toReal * ∫ x, f x * ∑ i, U i i x ∂uniform K := by
    rw [inner_eq_integral, ← hint]; apply integral_congr_ae
    filter_upwards [hFae, htr] with x hx hy; rw [hx, hy]
  have eU : ∀ i j, ‖U i j‖ ^ 2 = (volume K).toReal * ∫ x, U i j x ^ 2 ∂uniform K := by
    intro i j; rw [norm_sq_eq_integral, ← hint]
  have eT : ‖tr U‖ ^ 2 = (volume K).toReal * ∫ x, (∑ i, U i i x) ^ 2 ∂uniform K := by
    rw [norm_sq_eq_integral, ← hint]; apply integral_congr_ae
    filter_upwards [htr] with x hy; rw [hy]
  have eFr : frob U = (volume K).toReal * ∑ i, ∑ j, ∫ x, U i j x ^ 2 ∂uniform K := by
    unfold frob; simp_rw [eU, Finset.mul_sum]
  rw [eF, eI] at h1; rw [eFr, eI] at h2; rw [eT, eFr] at h3
  refine ⟨fun i j => U i j, fun i j => Lp.stronglyMeasurable _, fun i j => ?_, ⟨φ, hφ, fun i j => ?_⟩,
    ?_, ?_, ?_⟩
  · simp only [uniform]; exact (Lp.memLp _).smul_measure hcinv
  · simp only [uniform]
    simp_rw [eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), smul_eq_mul]
    have hc : ((volume K)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hcinv
    simpa using ENNReal.Tendsto.const_mul (hlim i j) (Or.inr hc)
  · exact le_of_mul_le_mul_left (by linarith) hcpos
  · exact le_of_mul_le_mul_left (by linarith) hcpos
  · exact le_of_mul_le_mul_left h3 hcpos

lemma le_gap {K : Set (Space n)} (form : (Space n → ℝ) → ℝ≥0∞) (M : ℝ) (hM : 0 < M)
    (h : ∀ f : Lp ℝ 2 (uniform K), ∫ x, f x ∂uniform K = 0 → f ≠ 0 →
      ENNReal.ofReal (‖f‖ ^ 2) ≤ ENNReal.ofReal M * form f) :
    ENNReal.ofReal (1 / M) ≤ gap K form := by
  unfold gap
  refine le_iInf fun f => le_iInf fun hf0 => le_iInf fun hfne => ?_
  have hpos : 0 < ‖f‖ ^ 2 := by have := norm_pos_iff.2 hfne; positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpos)) (Or.inl ENNReal.ofReal_ne_top)]
  calc ENNReal.ofReal (1 / M) * ENNReal.ofReal (‖f‖ ^ 2)
      ≤ ENNReal.ofReal (1 / M) * (ENNReal.ofReal M * form f) := by gcongr; exact h f hf0 hfne
    _ = form f := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hM.ne',
        ENNReal.ofReal_one, one_mul]

lemma onb_delta (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i j : Fin n) :
    ∑ l, b l i * b l j = if i = j then 1 else 0 := by
  have := b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at this
  simpa [EuclideanSpace.single_apply, eq_comm] using this

lemma parseval (b : OrthonormalBasis (Fin n) ℝ (Space n)) (v : Fin n → ℝ) :
    ∑ l, (∑ i, v i * b l i) ^ 2 = ∑ i, v i ^ 2 := by
  calc ∑ l, (∑ i, v i * b l i) ^ 2 = ∑ l, ∑ i, ∑ j, (v i * b l i) * (v j * b l j) := by
        simp [sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ l, (v i * b l i) * (v j * b l j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, v i * v j * ∑ l, b l i * b l j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ i, v i ^ 2 := by
        simp_rw [onb_delta b]; simp [sq]

lemma trace_identity (b : OrthonormalBasis (Fin n) ℝ (Space n)) (M : Fin n → Fin n → ℝ) :
    ∑ l, ∑ i, ∑ j, b l i * b l j * M i j = ∑ i, M i i := by
  calc ∑ l, ∑ i, ∑ j, b l i * b l j * M i j = ∑ i, ∑ j, (∑ l, b l i * b l j) * M i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ i, M i i := by simp_rw [onb_delta b]; simp

lemma frob_bound (b : OrthonormalBasis (Fin n) ℝ (Space n)) (M : Fin n → Fin n → ℝ) :
    ∑ l, (∑ i, ∑ j, b l i * b l j * M i j) ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
  have hq : ∀ l m, ∑ i, ∑ j, b l i * b m j * M i j = ∑ j, (∑ i, b l i * M i j) * b m j := by
    intro l m; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  calc ∑ l, (∑ i, ∑ j, b l i * b l j * M i j) ^ 2
      ≤ ∑ l, ∑ m, (∑ i, ∑ j, b l i * b m j * M i j) ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        exact Finset.single_le_sum (f := fun m => (∑ i, ∑ j, b l i * b m j * M i j) ^ 2)
          (fun m _ => sq_nonneg _) (Finset.mem_univ l)
    _ = ∑ l, ∑ j, (∑ i, b l i * M i j) ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp_rw [hq l]; exact parseval b _
    _ = ∑ j, ∑ i, M i j ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simpa [mul_comm] using parseval b (fun i => M i j)
    _ = ∑ i, ∑ j, M i j ^ 2 := Finset.sum_comm

lemma amgm_enn {a s lam : ℝ} {E : ℝ≥0∞} (hs : 0 ≤ s) (hl : 0 < lam)
    (h : ENNReal.ofReal (a ^ 2) ≤ 2 * E * ENNReal.ofReal s) :
    ENNReal.ofReal a ≤ ENNReal.ofReal lam * E + ENNReal.ofReal (s / (2 * lam)) := by
  by_cases hE : E = ⊤
  · rw [hE, ENNReal.mul_top (by simpa using hl)]; simp
  · have hE' : E = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hE).symm
    have he : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    rw [hE', ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hE', show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    set e := E.toReal
    set x := s / (2 * lam) with hxdef
    have hx : 0 ≤ x := by positivity
    have hs' : s = 2 * lam * x := by rw [hxdef]; field_simp
    rw [hs'] at h
    by_contra hcon
    push Not at hcon
    have hle : 0 ≤ lam * e + x := by positivity
    nlinarith [sq_nonneg (lam * e - x), mul_le_mul hcon.le hcon.le hle (by linarith)]

lemma ofReal_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, a i) ≤ ∑ i ∈ s, ENNReal.ofReal (a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

lemma finish {t q A B : ℝ} {S : ℝ≥0∞} (hA : 0 < A) (hB : 0 < B) (hq : q ≤ A * t)
    (hq0 : 0 ≤ q) (hS : ENNReal.ofReal t ≤ ENNReal.ofReal B * S + ENNReal.ofReal (t / 2)) :
    ENNReal.ofReal q ≤ ENNReal.ofReal (2 * A * B) * S := by
  have ht0 : 0 ≤ t := by nlinarith
  by_cases hSt : S = ⊤
  · rw [hSt, ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  · have hs0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hSt, ← ENNReal.ofReal_mul hB.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hS
    rw [← ENNReal.ofReal_toReal hSt, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : t ≤ 2 * B * S.toReal := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hA.le]

theorem coord_sharp {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {B : ℝ} (hB : 0 < B) (hcert : CertBound K 1 B)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    ENNReal.ofReal (1 / (n * B)) ≤ coordinateGap K b := by
  have hA : (0 : ℝ) < 1 := one_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have := isProb hopen hbdd hne
  unfold coordinateGap
  apply le_gap (coordinateForm K b) (n * B) (by positivity)
  intro f hf0 _
  obtain ⟨u, hum, hu, ⟨φ, hφ, hlim⟩, h1, h2, h3⟩ := cert_transfer hopen hbdd hne hcert f hf0
  set t := ∫ x, f x * ∑ i, u i i x ∂uniform K with ht_def
  set Fr := ∑ i, ∑ j, ∫ x, u i j x ^ 2 ∂uniform K with hFr
  set g : Fin n → Space n → ℝ := fun l x => ∑ i, ∑ j, b l i * b l j * u i j x with hg_def
  have hg : ∀ l, MemLp (g l) 2 (uniform K) := fun l =>
    memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ => (hu i j).const_mul _))
  have hfg : ∀ l, Integrable (fun x => f x * g l x) (uniform K) := fun l =>
    (Lp.memLp f).integrable_mul (hg l)
  have ht : t = ∑ l, ∫ x, f x * g l x ∂uniform K := by
    rw [ht_def, ← integral_finset_sum _ (fun l _ => hfg l)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← Finset.mul_sum]
    rw [trace_identity b (fun i j => u i j x)]
  have hs : ∑ l, ∫ x, g l x ^ 2 ∂uniform K ≤ Fr := by
    have hFr' : Fr = ∫ x, ∑ i, ∑ j, u i j x ^ 2 ∂uniform K := by
      rw [hFr, integral_finset_sum _
        (fun i _ => integrable_finset_sum _ (fun j _ => (hu i j).integrable_sq))]
      exact Finset.sum_congr rfl fun i _ =>
        (integral_finset_sum _ (fun j _ => (hu i j).integrable_sq)).symm
    rw [hFr', ← integral_finset_sum _ (fun l _ => (hg l).integrable_sq)]
    exact integral_mono (integrable_finset_sum _ (fun l _ => (hg l).integrable_sq))
      (integrable_finset_sum _ (fun i _ => integrable_finset_sum _
        (fun j _ => (hu i j).integrable_sq)))
      (fun x => frob_bound b (fun i j => u i j x))
  have hdir : ∀ l, ENNReal.ofReal (∫ x, f x * g l x ∂uniform K) ≤
      ENNReal.ofReal B * (chordForm K (b l) f / 2) +
        ENNReal.ofReal ((∫ x, g l x ^ 2 ∂uniform K) / (2 * B)) := by
    intro l
    refine amgm_enn (integral_nonneg fun x => sq_nonneg _) hB ?_
    rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    exact dir_bound hopen hbdd hconv hne f u hum hu φ hφ hlim (b.orthonormal.1 l) (fun i => b l i)
  have hsumS : ENNReal.ofReal t ≤
      ENNReal.ofReal B * ∑ l, (chordForm K (b l) f / 2) + ENNReal.ofReal (t / 2) := by
    calc ENNReal.ofReal t ≤ ∑ l, ENNReal.ofReal (∫ x, f x * g l x ∂uniform K) := by
          rw [ht]; exact ofReal_sum_le _ _
      _ ≤ ∑ l, (ENNReal.ofReal B * (chordForm K (b l) f / 2) +
            ENNReal.ofReal ((∫ x, g l x ^ 2 ∂uniform K) / (2 * B))) :=
          Finset.sum_le_sum fun l _ => hdir l
      _ = ENNReal.ofReal B * ∑ l, (chordForm K (b l) f / 2) +
            ENNReal.ofReal ((∑ l, ∫ x, g l x ^ 2 ∂uniform K) / (2 * B)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div,
            ENNReal.ofReal_sum_of_nonneg (fun l _ =>
              div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity))]
      _ ≤ ENNReal.ofReal B * ∑ l, (chordForm K (b l) f / 2) + ENNReal.ofReal (t / 2) := by
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          calc (∑ l, ∫ x, g l x ^ 2 ∂uniform K) / (2 * B) ≤ (B * t) / (2 * B) := by
                gcongr; linarith
            _ = t / 2 := by field_simp
  have key := finish (q := ‖f‖ ^ 2) hA hB (by rw [norm_sq_eq_integral]; exact h1) (by positivity)
    hsumS
  have e : ENNReal.ofReal (n * B) * coordinateForm K b f =
      ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) * (ENNReal.ofReal (2 * 1 * B) * ∑ l, (chordForm K (b l) f / 2)) := by
    unfold coordinateForm
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      show (2 * 1 * B : ℝ) = 2 * B by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp only [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    have h3 : ∀ x y : ℝ≥0∞, 2 * y * (2⁻¹ * x) = y * x := fun x y => by
      rw [mul_comm 2 y, mul_assoc, ← mul_assoc 2, h2, one_mul]
    rw [h3]; ring
  rw [e, ENNReal.mul_inv_cancel (by simp; omega) (by simp), one_mul]
  exact key

end KVAux_gap

namespace KVAux_P22
open HitRunGaps.Spectral HitRunGaps.Spectral.KV

lemma antiEnergy_nonneg {n : ℕ} {K : Set (Space n)} (G : Fin n → Fin n → L2 K) : 0 ≤ antiEnergy G := by
  unfold antiEnergy
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs <;> positivity

lemma cert_of_BA {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {B : ℝ} (hB : 0 < B) (hBA : babuskaAziz K ≤ ENNReal.ofReal B) : CertBound K 1 B := by
  have hΩ : IsDomain K := ⟨hopen, hbdd, hconv.isConnected hne⟩
  intro f hf
  obtain ⟨u, hdiv, hE⟩ := lemma_1_3 hΩ (lt_of_le_of_lt hBA ENNReal.ofReal_lt_top) ⟨f, hf⟩
  simp only at hdiv hE
  have hE' : fieldEnergy u ≤ B * ‖f‖ ^ 2 := by
    have := hE.trans (mul_le_mul_left hBA _)
    rw [← ENNReal.ofReal_mul hB.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this
  have hB3 := lemma_B_3 hΩ u
  refine ⟨fun i j => (u.val i).grad j, ?_, ?_, ?_, ?_⟩
  · choose φ hφ h1 h2 using fun i => u.property i
    exact ⟨fun k i => φ i k, fun k i => hφ i k, fun i j => h2 i j⟩
  · show ‖f‖ ^ 2 ≤ 1 * inner ℝ f (divergence u)
    rw [hdiv, real_inner_self_eq_norm_sq, one_mul]
  · show fieldEnergy u ≤ B * inner ℝ f (divergence u)
    rw [hdiv, real_inner_self_eq_norm_sq]; exact hE'
  · show ‖divergence u‖ ^ 2 ≤ fieldEnergy u
    rw [hB3]; linarith [antiEnergy_nonneg (antiGradient u)]

end KVAux_P22

open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)}
    (hopen : IsOpen K) (hbounded : Bornology.IsBounded K) (hconvex : Convex ℝ K)
    (hne : K.Nonempty) (hBA : babuskaAziz K < ⊤)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    1 / ((n : ENNReal) * babuskaAziz K) ≤ coordinateGap K b := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hgen : ∀ B : ℝ, 0 < B → babuskaAziz K ≤ ENNReal.ofReal B →
      ENNReal.ofReal (1 / (n * B)) ≤ coordinateGap K b := fun B hB hle =>
    KVAux_gap.coord_sharp hn hopen hbounded hconvex hne hB
      (KVAux_P22.cert_of_BA hopen hbounded hconvex hne hB hle) b
  by_cases h0 : babuskaAziz K = 0
  · rw [h0, mul_zero, ENNReal.div_zero one_ne_zero, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have hB : (0 : ℝ) < 1 / (n * ((r : ℝ) + 1)) := by positivity
    refine le_trans ?_ (hgen _ hB (by rw [h0]; exact zero_le))
    rw [show (1 : ℝ) / (n * (1 / (n * ((r : ℝ) + 1)))) = r + 1 by field_simp]
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  · have hBt : babuskaAziz K ≠ ⊤ := hBA.ne
    have hpos : 0 < (babuskaAziz K).toReal := ENNReal.toReal_pos h0 hBt
    have h := hgen _ hpos (ENNReal.ofReal_toReal hBt).ge
    convert h using 1
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul hnpos.le,
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hBt]
