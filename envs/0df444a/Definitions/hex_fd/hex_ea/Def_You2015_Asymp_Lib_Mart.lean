-- Prove2me | Definitions.hex_fd.hex_ea.Def_You2015_Asymp_Lib_Mart
-- name    : You2015_Asymp_Lib_Mart
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:14.412052+00:00
-- url     : https://prove2.me/theorems/fdea620a-6d19-557e-9957-820e478b188c
-- title:
--   Support library for You et al. (2015): martingale part of the hybrid SDE solution
-- statement:
--   Properties of the continuous martingale part
--   $$M(t)=x(t)-x_0-\int_0^t\big(f(x(s),r(s),s)+u(x(\delta_s),r(s),s)\big)\,ds$$
--   of a solution $x$ of the sampled-data hybrid SDE in You, Liu, Lu, Mao and Qiu (2015):
--
--   1. linear growth bounds for the drift $|F(s)|\le K_1|x(s)|+K_3|x(\delta_s)|$ and the diffusion $\sum_k|g_k|^2\le K_2^2|x|^2$;
--   2. almost every path is continuous with a locally integrable drift; $M$ is continuous, adapted, square integrable, and each coordinate is a martingale;
--   3. optional stopping: for a stopping time $\sigma$ and bounded $\mathcal F_a$-measurable weights, the stopped increments of $M$ have zero mean, their products have the conditional covariance of the Itô integrals, and
--   $$\mathbb E|M(b\wedge\sigma)-M(a\wedge\sigma)|^2=\mathbb E\int_a^b\mathbf 1_{\{v\le\sigma\}}\sum_k|g_k|^2\,dv;$$
--   4. the Itô isometry $\mathbb E|M(b)-M(a)|^2=\mathbb E\int_a^b\sum_k|g_k|^2\,dv$ and the Doob maximal inequality
--   $$\mathbb E\sup_{a\le t\le b}|M(t)-M(a)|^2\le 4\,\mathbb E\int_a^b\sum_k|g_k|^2\,dv.$$
--
--   These are the martingale estimates behind Lemma 3.4 and Theorems 3.1–3.2 of the paper.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_8d.hex_2e.Def_You2015_Asymp_Lib_ItoL
import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped
import Theorems.hex_d8.hex_b0.Thm_AvramDividend_Classical_avram_ga_a424_continuous_martingale_dyadic_discrete_L2_maximal
import Theorems.hex_1c.hex_71.Thm_AvramDividend_Classical_avram_ga_a421_continuous_real_martingale_horizon_L2_maximal_integrable
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace You2015.Asymp.Lib
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
section Mart
variable {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
  {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
  {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
  {K₁ K₂ K₃ : ℝ} {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
  {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
theorem mart_meas_of_ae {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (hc : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A) {t : ℝ≥0} {E : Type*}
    [MeasurableSpace E] {f g : Ω → E} (hg : Measurable[𝓕 t] g) (hfg : f =ᵐ[P] g) :
    Measurable[𝓕 t] f := by
  intro B hB
  set D := {ω | f ω ≠ g ω} with hDdef
  have hD : P D = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hfg; simpa [D] using hfg
  have hDm : ∀ A ⊆ D, MeasurableSet[𝓕 t] A := fun A hA =>
    𝓕.mono bot_le _ (hc A (measure_mono_null hA hD))
  have : f ⁻¹' B = (g ⁻¹' B ∩ Dᶜ) ∪ (f ⁻¹' B ∩ D) := by
    ext ω; by_cases h : f ω = g ω <;> simp [D, h]
  rw [this]
  exact ((hg hB).inter (hDm D le_rfl).compl).union (hDm _ Set.inter_subset_right)
theorem mart_sm_of_ae {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (hc : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A) {t : ℝ≥0} {n : ℕ}
    {f g : Ω → EuclideanSpace ℝ (Fin n)} (hg : StronglyMeasurable[𝓕 t] g) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] f :=
  (mart_meas_of_ae hc hg.measurable hfg).stronglyMeasurable
theorem mart_sm_of_ae_real {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (hc : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A) {t : ℝ≥0}
    {f g : Ω → ℝ} (hg : StronglyMeasurable[𝓕 t] g) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] f :=
  (mart_meas_of_ae hc hg.measurable hfg).stronglyMeasurable
theorem mart_int_mul_condExp {P : Measure Ω} [IsFiniteMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
    (a : ℝ≥0) {Y Z : Ω → ℝ} (hY : StronglyMeasurable[𝓕 a] Y) (hYZ : Integrable (Y * Z) P)
    (hZ : Integrable Z P) : ∫ ω, Y ω * Z ω ∂P = ∫ ω, Y ω * (P[Z|𝓕 a]) ω ∂P := by
  have h1 : ∫ ω, (P[Y * Z|𝓕 a]) ω ∂P = ∫ ω, (Y * Z) ω ∂P := integral_condExp (𝓕.le a)
  rw [← show ∫ ω, (Y * Z) ω ∂P = ∫ ω, Y ω * Z ω ∂P from rfl, ← h1]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hY hYZ hZ)
theorem mart_int_mul_zero {P : Measure Ω} [IsFiniteMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
    (a : ℝ≥0) {Y Z : Ω → ℝ} (hY : StronglyMeasurable[𝓕 a] Y) (hYZ : Integrable (Y * Z) P)
    (hZ : Integrable Z P) (h0 : P[Z|𝓕 a] =ᵐ[P] 0) : ∫ ω, Y ω * Z ω ∂P = 0 := by
  rw [mart_int_mul_condExp 𝓕 a hY hYZ hZ]
  rw [integral_congr_ae (h0.mono fun ω h => by simp [h] :
    (fun ω => Y ω * (P[Z|𝓕 a]) ω) =ᵐ[P] 0)]
  simp
theorem mart_primitive_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hF : ∀ c : ℝ, IntegrableOn F (Set.Icc 0 c))
    (hneg : ∀ s ≤ (0 : ℝ), F s = F 0) :
    Continuous (fun t : ℝ≥0 => ∫ s in Set.Icc (0 : ℝ) t, F s) := by
  have hII : ∀ a b, IntervalIntegrable F volume a b := by
    intro a b
    set c := |a| + |b|
    have hc : IntegrableOn F (Set.Icc (-c) c) := by
      have h1 : IntegrableOn F (Set.Icc (-c) 0) := by
        have : IntegrableOn (fun _ : ℝ => F 0) (Set.Icc (-c) 0) := integrableOn_const
          (by simp)
        refine this.congr_fun (fun s hs => (hneg s hs.2).symm) measurableSet_Icc
      have h2 := hF c
      refine (h1.union h2).mono_set ?_
      intro s hs
      rcases le_total s 0 with h | h
      · exact Or.inl ⟨hs.1, h⟩
      · exact Or.inr ⟨h, hs.2⟩
    refine (hc.mono_set ?_).intervalIntegrable
    intro s hs
    rw [Set.mem_uIcc] at hs
    constructor <;> rcases hs with hs | hs <;>
      cases abs_le.1 (le_refl |a|) <;> cases abs_le.1 (le_refl |b|) <;>
      simp only [c] at * <;> linarith [abs_nonneg a, abs_nonneg b, le_abs_self a, le_abs_self b,
        neg_abs_le a, neg_abs_le b, hs.1, hs.2]
  have hc := (intervalIntegral.continuous_primitive hII 0).comp NNReal.continuous_coe
  refine hc.congr fun t => ?_
  simp only [Function.comp]
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), integral_Icc_eq_integral_Ioc]
theorem mart_coord_sm {m' : MeasurableSpace Ω} {n : ℕ} {f : Ω → EuclideanSpace ℝ (Fin n)}
    (h : StronglyMeasurable[m'] f) (i : Fin n) : StronglyMeasurable[m'] (fun ω => f ω i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable h
theorem mart_sum_apply {ι : Type*} {n : ℕ} (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (∑ k ∈ s, v k) i = ∑ k ∈ s, v k i := by simp
theorem mart_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
theorem mart_enorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ a, ‖f a‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun _ => by positivity)]
  refine lintegral_congr fun a => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
theorem mart_prog_sm {E : Type*} [TopologicalSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (T : ℝ≥0) :
    StronglyMeasurable (fun q : Ω × ℝ => X (min q.2.toNNReal T) q.1) := by
  have h := hX T
  let φ : Ω × ℝ → Set.Iic T × Ω :=
    fun q => (⟨min q.2.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩, q.1)
  have hφ : @Measurable _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 T)) φ := by
    apply Measurable.prodMk
    · exact ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk
    · exact measurable_fst.mono le_rfl (𝓕.le T)
  exact h.comp_measurable hφ
theorem mart_lint_meas {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (a b : ℝ≥0) :
    Measurable (fun ω => ∫⁻ v in Set.Ioc (a : ℝ) b, ‖X v.toNNReal ω‖ₑ ^ 2) := by
  have hm : Measurable (fun q : Ω × ℝ => (Set.Ioc (a : ℝ) b).indicator
      (fun v => ‖X (min v.toNNReal b) q.1‖ₑ ^ 2) q.2) := by
    refine Measurable.indicator ?_ (measurableSet_Ioc.preimage measurable_snd)
    exact (mart_prog_sm hX b).enorm.pow_const 2
  have heq : (fun ω => ∫⁻ v in Set.Ioc (a : ℝ) b, ‖X v.toNNReal ω‖ₑ ^ 2) = fun ω =>
      ∫⁻ v, (Set.Ioc (a : ℝ) b).indicator (fun v => ‖X (min v.toNNReal b) (ω, v).1‖ₑ ^ 2)
        (ω, v).2 := by
    funext ω
    simp only
    rw [lintegral_indicator measurableSet_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hv.2)]
  rw [heq]
  exact hm.lintegral_prod_right'
theorem mart_sec_aem {E : Type*} [NormedAddCommGroup E] {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive 𝓕 X) (a b : ℝ≥0) (ω : Ω) :
    AEStronglyMeasurable (fun v : ℝ => X v.toNNReal ω) (volume.restrict (Set.Ioc (a : ℝ) b)) := by
  refine ((mart_prog_sm hX b).comp_measurable
    (measurable_const.prodMk measurable_id : Measurable fun v : ℝ => (ω, v))
    ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  simp only [Function.comp]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hv.2)]
theorem drift_bound (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃) (s : ℝ≥0) (ω : Ω) :
    ‖drift S f u τ x s ω‖ ≤ K₁ * ‖x s ω‖ + K₃ * ‖x (delta τ s) ω‖ := by
  unfold drift
  refine (norm_add_le _ _).trans (add_le_add (h21.2.2.2 _ _ _).1 ?_)
  have := h22.2.1 (x (delta τ s) ω) 0 (S.r s ω) s
  rw [h22.2.2, sub_zero, sub_zero] at this
  exact this
theorem diff_bound (h21 : Assumption21 f g K₁ K₂) (s : ℝ≥0) (ω : Ω) :
    ∑ k, ‖g (x s ω) (S.r s ω) s k‖ ^ 2 ≤ K₂ ^ 2 * ‖x s ω‖ ^ 2 := by
  exact (h21.2.2.2 _ _ _).2
theorem goodSet_ae (hx : IsSol S f u g τ x₀ x J) : ∀ᵐ ω ∂P, ω ∈ goodSet S f u τ x := by
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, IntegrableOn (fun s : ℝ => drift S f u τ x s.toNNReal ω)
      (Set.Icc 0 (((k : ℝ≥0)) : ℝ)) := by
    rw [ae_all_iff]; intro k; filter_upwards [hx.eq k] with ω h using h.1
  filter_upwards [hx.cont, h1] with ω hc hi
  refine ⟨hc, fun t => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (t : ℝ)
  exact (hi k).mono_set (Set.Icc_subset_Icc le_rfl (by simpa using hk))
theorem martC_cont (ω : Ω) : Continuous (fun t => martC S f u τ x₀ x t ω) := by
  unfold martC
  by_cases h : ω ∈ goodSet S f u τ x
  · simp only [h, if_true]
    refine (h.1.sub continuous_const).sub (mart_primitive_cont (fun c => ?_) (fun s hs => ?_))
    · rcases le_total c 0 with hc | hc
      · exact (h.2 0).mono_set (Set.Icc_subset_Icc le_rfl (by simpa using hc))
      · have := h.2 c.toNNReal
        simpa [Real.coe_toNNReal _ hc] using this
    · simp [Real.toNNReal_of_nonpos hs]
  · simp only [h, if_false]; exact continuous_const
theorem x_eq_martC {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (t : ℝ≥0) :
    x t ω = x₀ + (∫ s in Set.Icc (0 : ℝ) t, drift S f u τ x s.toNNReal ω)
      + martC S f u τ x₀ x t ω := by
  unfold martC; simp only [hω, if_true]; abel
theorem martC_ae_eq (hx : IsSol S f u g τ x₀ x J) (t : ℝ≥0) :
    martC S f u τ x₀ x t =ᵐ[P] fun ω => ∑ k, J k t ω := by
  filter_upwards [goodSet_ae hx, hx.eq t] with ω hω he
  unfold martC; simp only [hω, if_true]; rw [he.2]; abel
theorem martC_adapted (hx : IsSol S f u g τ x₀ x J) (t : ℝ≥0) :
    StronglyMeasurable[S.𝓕 t] (martC S f u τ x₀ x t) := by
  refine mart_sm_of_ae S.usual.2 ?_ (martC_ae_eq hx t)
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ => (hx.ito k).2.2.1 t
theorem martC_memLp (hx : IsSol S f u g τ x₀ x J) (t : ℝ≥0) :
    MemLp (martC S f u τ x₀ x t) 2 P := by
  refine MemLp.ae_eq (martC_ae_eq hx t).symm ?_
  exact memLp_finsetSum _ fun k _ => ito_memLp S.brownian (hx.ito k) t
theorem martC_martingale (hx : IsSol S f u g τ x₀ x J) (i : Fin n) :
    Martingale (fun t ω => martC S f u τ x₀ x t ω i) S.𝓕 P := by
  refine ⟨fun t => mart_coord_sm (martC_adapted hx t) i, fun s t hst => ?_⟩
  have hJ2 : ∀ k t, MemLp (fun ω => J k t ω i) 2 P := fun k t =>
    (ito_memLp S.brownian (hx.ito k) t).eval_piLp i
  have hM2 : ∀ t, MemLp (fun ω => martC S f u τ x₀ x t ω i) 2 P := fun t =>
    (martC_memLp hx t).eval_piLp i
  have hdec : (fun ω => martC S f u τ x₀ x t ω i) =ᵐ[P]
      (fun ω => martC S f u τ x₀ x s ω i) + fun ω => ∑ k, (J k t ω - J k s ω) i := by
    filter_upwards [martC_ae_eq hx t, martC_ae_eq hx s] with ω h1 h2
    simp only [Pi.add_apply, h1, h2, mart_sum_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
    ring
  have hD2 : ∀ k, MemLp (fun ω => (J k t ω - J k s ω) i) 2 P := fun k =>
    ((ito_memLp S.brownian (hx.ito k) t).sub (ito_memLp S.brownian (hx.ito k) s)).eval_piLp i
  have hint : Integrable (fun ω => ∑ k, (J k t ω - J k s ω) i) P :=
    integrable_finsetSum _ fun k _ => (hD2 k).integrable one_le_two
  refine (condExp_congr_ae hdec).trans ?_
  refine (condExp_add ((hM2 s).integrable one_le_two) hint _).trans ?_
  rw [condExp_of_stronglyMeasurable (S.𝓕.le s) (mart_coord_sm (martC_adapted hx s) i)
    ((hM2 s).integrable one_le_two)]
  have h0 : P[fun ω => ∑ k, (J k t ω - J k s ω) i | S.𝓕 s] =ᵐ[P] 0 := by
    have := condExp_finsetSum (μ := P) (m := S.𝓕 s) (s := Finset.univ)
      (f := fun k ω => (J k t ω - J k s ω) i) (fun k _ => (hD2 k).integrable one_le_two)
    have heqf : (fun ω => ∑ k, (J k t ω - J k s ω) i) =
        ∑ k, (fun ω => (J k t ω - J k s ω) i) := by
      funext ω; simp [Finset.sum_apply]
    rw [heqf]
    refine this.trans ?_
    have hk : ∀ k, P[fun ω => (J k t ω - J k s ω) i | S.𝓕 s] =ᵐ[P] 0 := fun k =>
      ito_condExp_incr S.brownian (hx.ito k) hst i
    filter_upwards [ae_all_iff.2 hk] with ω hω
    rw [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun k _ => hω k
  filter_upwards [h0] with ω hω
  rw [Pi.add_apply, hω, Pi.zero_apply, add_zero]
theorem mart_isStoppingTime {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} (hσ : IsStop 𝓕 σ) :
    IsStoppingTime 𝓕 (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  have e : {ω | ((σ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | σ ω ≤ t} := by
    ext ω; exact WithTop.coe_le_coe
  rw [e]; exact hσ t
theorem mart_stopped_apply {β : Type*} (U : ℝ≥0 → Ω → β) (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess U (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) t ω = U (min t (σ ω)) ω := by
  show U (min (t : WithTop ℝ≥0) ((σ ω : ℝ≥0) : WithTop ℝ≥0)).untopA ω = _
  rw [← WithTop.coe_min]; rfl
theorem mart_stopped_mart {𝓕 : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P)
    (hc : ∀ ω, Continuous fun t => N t ω) {σ : Ω → ℝ≥0} (hσ : IsStop 𝓕 σ) :
    Martingale (fun t ω => N (min t (σ ω)) ω) 𝓕 P := by
  have h := EthierKurtz.rightCont_martingale_stopped P 𝓕 N hN
    (fun ω t => (hc ω).continuousAt.continuousWithinAt) _ (mart_isStoppingTime hσ)
  have e : stoppedProcess N (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) =
      fun t ω => N (min t (σ ω)) ω := by
    funext t ω; exact mart_stopped_apply N σ t ω
  rwa [e] at h
theorem mart_mart_int_zero {𝓕 : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P)
    {a b : ℝ≥0} (hab : a ≤ b) {Y : Ω → ℝ} (hY : StronglyMeasurable[𝓕 a] Y)
    (hYZ : Integrable (fun ω => Y ω * (N b ω - N a ω)) P) :
    ∫ ω, Y ω * (N b ω - N a ω) ∂P = 0 := by
  have hZ : Integrable (fun ω => N b ω - N a ω) P := (hN.integrable b).sub (hN.integrable a)
  refine mart_int_mul_zero 𝓕 a hY hYZ hZ ?_
  have h1 := hN.2 a b hab
  have h2 := condExp_sub (m := 𝓕 a) (hN.integrable b) (hN.integrable a)
  rw [condExp_of_stronglyMeasurable (𝓕.le a) (hN.1 a) (hN.integrable a)] at h2
  filter_upwards [h1, h2] with ω h1 h2
  rw [show (fun ω => N b ω - N a ω) = N b - N a from rfl, h2]
  simp [h1]
theorem mart_coord_cont (i : Fin n) (ω : Ω) :
    Continuous fun t => martC S f u τ x₀ x t ω i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp (martC_cont ω)
theorem mart_stopped_coord (hx : IsSol S f u g τ x₀ x J) {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ)
    (i : Fin n) :
    Martingale (fun t ω => martC S f u τ x₀ x (min t (σ ω)) ω i) S.𝓕 P :=
  mart_stopped_mart (martC_martingale hx i) (mart_coord_cont i) hσ
theorem mart_stopped_incr_gen (hx : IsSol S f u g τ x₀ x J) {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ)
    {a b : ℝ≥0} (hab : a ≤ b) {Y : Ω → ℝ} (hY : StronglyMeasurable[S.𝓕 a] Y) (i : Fin n)
    (hYZ : Integrable (fun ω => Y ω * (martC S f u τ x₀ x (min b (σ ω)) ω i -
      martC S f u τ x₀ x (min a (σ ω)) ω i)) P) :
    ∫ ω, Y ω * (martC S f u τ x₀ x (min b (σ ω)) ω i -
      martC S f u τ x₀ x (min a (σ ω)) ω i) ∂P = 0 :=
  mart_mart_int_zero (mart_stopped_coord hx hσ i) hab hY hYZ
theorem mart_coord_sm' {α : Type*} {m' : MeasurableSpace α} {f : α → EuclideanSpace ℝ (Fin n)}
    (h : StronglyMeasurable[m'] f) (i : Fin n) : StronglyMeasurable[m'] (fun a => f a i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable h
theorem mart_int_sm_gen {Ω' : Type*} [MeasurableSpace Ω'] {X : ℝ≥0 → Ω' → ℝ} {t : ℝ≥0}
    (hX : StronglyMeasurable (fun p : Set.Iic t × Ω' => X p.1 p.2)) :
    StronglyMeasurable (fun ω => ∫ s in Set.Icc (0 : ℝ) t, X s.toNNReal ω) := by
  let φ : Ω' × ℝ → Set.Iic t × Ω' := fun q =>
    (⟨min q.2.toNNReal t, Set.mem_Iic.2 (min_le_right _ _)⟩, q.1)
  have hφ : Measurable φ :=
    ((measurable_snd.real_toNNReal.min measurable_const).subtype_mk).prodMk measurable_fst
  have hs : StronglyMeasurable (fun q => X (φ q).1 (φ q).2) := hX.comp_measurable hφ
  have h := hs.integral_prod_right' (ν := volume.restrict (Set.Icc (0 : ℝ) t))
  convert h using 1
  funext ω
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  simp only [φ]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
noncomputable def mart_psi (S : HybridSetup P m N Γ r₀)
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (k : Fin m) (i l : Fin n) (v : ℝ≥0) (ω : Ω) : ℝ :=
  (g (x v ω) (S.r v ω) v k) i * (g (x v ω) (S.r v ω) v k) l
theorem mart_psi_prog (hx : IsSol S f u g τ x₀ x J) (k : Fin m) (i l : Fin n) :
    IsStronglyProgressive S.𝓕 (mart_psi S g x k i l) := fun t =>
  (mart_coord_sm' ((hx.ito k).1 t) i).mul (mart_coord_sm' ((hx.ito k).1 t) l)
theorem mart_psi_enorm_le (k : Fin m) (i l : Fin n) (v : ℝ≥0) (ω : Ω) :
    ‖mart_psi S g x k i l v ω‖ₑ ≤ ‖g (x v ω) (S.r v ω) v k‖ₑ ^ 2 := by
  unfold mart_psi
  rw [enorm_mul, sq]
  exact mul_le_mul' (PiLp.enorm_apply_le _ i) (PiLp.enorm_apply_le _ l)
theorem mart_H_fin (hx : IsSol S f u g τ x₀ x J) (k : Fin m) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∫⁻ v in Set.Ioc (0 : ℝ) T,
      ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 < ⊤ := by
  have h := (hx.ito k).2.1 T
  have hm := mart_lint_meas (hx.ito k).1 0 T
  simp only [NNReal.coe_zero] at hm
  have e : (fun ω => ∫⁻ v in Set.Icc (0 : ℝ) T,
      ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2) = fun ω =>
      ∫⁻ v in Set.Ioc (0 : ℝ) T, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 := by
    funext ω; exact setLIntegral_congr Ioc_ae_eq_Icc.symm
  rw [e] at h
  exact ae_lt_top hm h.ne
def mart_G (S : HybridSetup P m N Γ r₀)
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (i l : Fin n) : Set Ω :=
  {ω | ∀ k : Fin m, ∀ c : ℝ,
    IntegrableOn (fun s : ℝ => mart_psi S g x k i l s.toNNReal ω) (Set.Icc 0 c)}
theorem mart_G_of_fin (hx : IsSol S f u g τ x₀ x J) {i l : Fin n} {ω : Ω}
    (h : ∀ k : Fin m, ∀ c : ℕ, ∫⁻ v in Set.Ioc (0 : ℝ) (c : ℝ≥0),
      ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 < ⊤) :
    ω ∈ mart_G S g x i l := by
  intro k c
  obtain ⟨N0, hN0⟩ := exists_nat_ge c
  refine IntegrableOn.mono_set ?_ (Set.Icc_subset_Icc le_rfl hN0)
  have hae := mart_sec_aem (mart_psi_prog hx k i l) 0 (N0 : ℝ≥0) ω
  simp only [NNReal.coe_zero, NNReal.coe_natCast] at hae
  refine (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 ⟨hae, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun v => mart_psi_enorm_le k i l _ ω) ?_
  simpa using h k N0
theorem mart_G_ae (hx : IsSol S f u g τ x₀ x J) (i l : Fin n) :
    ∀ᵐ ω ∂P, ω ∈ mart_G S g x i l := by
  have h2 : ∀ᵐ ω ∂P, ∀ k : Fin m, ∀ c : ℕ, ∫⁻ v in Set.Ioc (0 : ℝ) (c : ℝ≥0),
      ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 < ⊤ :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun c => mart_H_fin hx k c
  filter_upwards [h2] with ω hω
  exact mart_G_of_fin hx hω
noncomputable def mart_A (S : HybridSetup P m N Γ r₀)
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (i l : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k : Fin m, ∫ s in Set.Icc (0 : ℝ) t, mart_psi S g x k i l s.toNNReal ω
theorem mart_A_sm (hx : IsSol S f u g τ x₀ x J) (i l : Fin n) (t : ℝ≥0) :
    StronglyMeasurable[S.𝓕 t] (mart_A S g x i l t) :=
  Finset.stronglyMeasurable_fun_sum _ fun k _ =>
    @mart_int_sm_gen Ω (S.𝓕 t) _ t (mart_psi_prog hx k i l t)
theorem mart_A_int (hx : IsSol S f u g τ x₀ x J) (i l : Fin n) (t : ℝ≥0) :
    Integrable (mart_A S g x i l t) P := by
  refine integrable_finsetSum _ fun k _ => ?_
  refine ⟨((@mart_int_sm_gen Ω (S.𝓕 t) _ t (mart_psi_prog hx k i l t)).mono
    (S.𝓕.le t)).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω => (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono fun v => mart_psi_enorm_le k i l _ ω)) ((hx.ito k).2.1 t)
theorem mart_A_cont {i l : Fin n} {ω : Ω} (hω : ω ∈ mart_G S g x i l) :
    Continuous (fun t => mart_A S g x i l t ω) := by
  unfold mart_A
  refine continuous_finsetSum _ fun k _ => mart_primitive_cont (hω k) fun s hs => ?_
  simp only [Real.toNNReal_of_nonpos hs, Real.toNNReal_zero]
theorem mart_A_sub {i l : Fin n} {ω : Ω} (hω : ω ∈ mart_G S g x i l) {s t : ℝ≥0} (hst : s ≤ t) :
    mart_A S g x i l t ω - mart_A S g x i l s ω =
      ∑ k, ∫ v in Set.Ioc (s : ℝ) t, mart_psi S g x k i l v.toNNReal ω := by
  unfold mart_A
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hI : ∀ c : ℝ≥0, IntervalIntegrable (fun v : ℝ => mart_psi S g x k i l v.toNNReal ω)
      volume 0 c := fun c =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg c)).2 (hω k c)
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg s),
    intervalIntegral.integral_interval_sub_left (hI t) (hI s),
    intervalIntegral.integral_of_le (by exact_mod_cast hst)]
open Classical in
noncomputable def mart_Q (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (i l : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ mart_G S g x i l then
    martC S f u τ x₀ x t ω i * martC S f u τ x₀ x t ω l - mart_A S g x i l t ω
  else 0
theorem mart_Q_cont (i l : Fin n) (ω : Ω) :
    Continuous (fun t => mart_Q S f u g τ x₀ x i l t ω) := by
  by_cases h : ω ∈ mart_G S g x i l
  · simp only [mart_Q, h, if_true]
    exact ((mart_coord_cont i ω).mul (mart_coord_cont l ω)).sub (mart_A_cont h)
  · simp only [mart_Q, h, if_false]
    exact continuous_const
theorem mart_Q_ae (hx : IsSol S f u g τ x₀ x J) (i l : Fin n) (t : ℝ≥0) :
    mart_Q S f u g τ x₀ x i l t =ᵐ[P] fun ω =>
      martC S f u τ x₀ x t ω i * martC S f u τ x₀ x t ω l - mart_A S g x i l t ω := by
  filter_upwards [mart_G_ae hx i l] with ω hω
  simp [mart_Q, hω]
theorem mart_condExp_sum_congr {P : Measure Ω} (𝓕 : Filtration ℝ≥0 mΩ) (a : ℝ≥0) {ι : Type*}
    [Fintype ι] [Countable ι] {F G : ι → Ω → ℝ} (hF : ∀ k, Integrable (F k) P)
    (hG : ∀ k, Integrable (G k) P) (h : ∀ k, P[F k|𝓕 a] =ᵐ[P] P[G k|𝓕 a]) :
    P[fun ω => ∑ k, F k ω|𝓕 a] =ᵐ[P] P[fun ω => ∑ k, G k ω|𝓕 a] := by
  have e1 : (fun ω => ∑ k, F k ω) = ∑ k, F k := by funext ω; simp [Finset.sum_apply]
  have e2 : (fun ω => ∑ k, G k ω) = ∑ k, G k := by funext ω; simp [Finset.sum_apply]
  rw [e1, e2]
  refine (condExp_finsetSum (μ := P) (s := Finset.univ) (fun k _ => hF k) (𝓕 a)).trans ?_
  refine EventuallyEq.trans ?_ (condExp_finsetSum (μ := P) (s := Finset.univ)
    (fun k _ => hG k) (𝓕 a)).symm
  filter_upwards [ae_all_iff.2 h] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => hω k
theorem mart_condExp_incr_zero {𝓕 : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓕 P) {a b : ℝ≥0} (hab : a ≤ b) :
    P[fun ω => N b ω - N a ω|𝓕 a] =ᵐ[P] 0 := by
  have h1 := hN.2 a b hab
  have h2 := condExp_sub (m := 𝓕 a) (hN.integrable b) (hN.integrable a)
  rw [condExp_of_stronglyMeasurable (𝓕.le a) (hN.1 a) (hN.integrable a)] at h2
  filter_upwards [h1, h2] with ω h1 h2
  rw [show (fun ω => N b ω - N a ω) = N b - N a from rfl, h2]
  simp [h1]
theorem mart_condExp_mul_incr {𝓕 : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓕 P) {a b : ℝ≥0} (hab : a ≤ b) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[𝓕 a] Y) (hYZ : Integrable (fun ω => Y ω * (N b ω - N a ω)) P) :
    P[fun ω => Y ω * (N b ω - N a ω)|𝓕 a] =ᵐ[P] 0 := by
  have hZ : Integrable (fun ω => N b ω - N a ω) P := (hN.integrable b).sub (hN.integrable a)
  have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hY hYZ hZ
  filter_upwards [h, mart_condExp_incr_zero hN hab] with ω h h0
  rw [show (fun ω => Y ω * (N b ω - N a ω)) = Y * fun ω => N b ω - N a ω from rfl, h]
  simp [h0]
theorem mart_cov_condExp (hx : IsSol S f u g τ x₀ x J) (i l : Fin n) {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω => (martC S f u τ x₀ x t ω i - martC S f u τ x₀ x s ω i) *
      (martC S f u τ x₀ x t ω l - martC S f u τ x₀ x s ω l)|S.𝓕 s] =ᵐ[P]
    P[fun ω => mart_A S g x i l t ω - mart_A S g x i l s ω|S.𝓕 s] := by
  have hD2 : ∀ k (j : Fin n), MemLp (fun ω => (J k t ω - J k s ω) j) 2 P := fun k j =>
    ((ito_memLp S.brownian (hx.ito k) t).sub (ito_memLp S.brownian (hx.ito k) s)).eval_piLp j
  have hite : ∀ k k' : Fin m, Integrable (fun ω => if k = k' then
      ∫ v in Set.Ioc (s : ℝ) t, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i *
        (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k') l else 0) P := by
    intro k k'
    by_cases hk : k = k'
    · subst hk
      simpa using ito_cov_integrable S.brownian (hx.ito k) (hx.ito k) s t i l
    · simp [hk]
  have h1 : (fun ω => (martC S f u τ x₀ x t ω i - martC S f u τ x₀ x s ω i) *
      (martC S f u τ x₀ x t ω l - martC S f u τ x₀ x s ω l)) =ᵐ[P]
      fun ω => ∑ k, ∑ k', (J k t ω - J k s ω) i * (J k' t ω - J k' s ω) l := by
    filter_upwards [martC_ae_eq hx t, martC_ae_eq hx s] with ω h1 h2
    rw [h1, h2, ← Finset.sum_mul_sum]
    simp only [mart_sum_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
  have h2 : (fun ω => mart_A S g x i l t ω - mart_A S g x i l s ω) =ᵐ[P]
      fun ω => ∑ k, ∑ k', if k = k' then
        ∫ v in Set.Ioc (s : ℝ) t, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i *
          (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k') l else 0 := by
    filter_upwards [mart_G_ae hx i l] with ω hω
    rw [mart_A_sub hω hst]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rfl
  refine (condExp_congr_ae h1).trans (EventuallyEq.trans ?_ (condExp_congr_ae h2).symm)
  refine mart_condExp_sum_congr S.𝓕 s
    (F := fun k ω => ∑ k', (J k t ω - J k s ω) i * (J k' t ω - J k' s ω) l)
    (G := fun k ω => ∑ k', if k = k' then
        ∫ v in Set.Ioc (s : ℝ) t, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i *
          (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k') l else 0)
    (fun k => integrable_finsetSum _ fun k' _ => (hD2 k i).integrable_mul (hD2 k' l))
    (fun k => integrable_finsetSum _ fun k' _ => hite k k') fun k => ?_
  exact mart_condExp_sum_congr S.𝓕 s
    (F := fun k' ω => (J k t ω - J k s ω) i * (J k' t ω - J k' s ω) l)
    (G := fun k' ω => if k = k' then
        ∫ v in Set.Ioc (s : ℝ) t, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i *
          (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k') l else 0)
    (fun k' => (hD2 k i).integrable_mul (hD2 k' l)) (fun k' => hite k k')
    fun k' => ito_condExp_cov S.brownian (hx.ito k) (hx.ito k') hst i l
theorem mart_Q_sm (hx : IsSol S f u g τ x₀ x J) (i l : Fin n) (t : ℝ≥0) :
    StronglyMeasurable[S.𝓕 t] (mart_Q S f u g τ x₀ x i l t) := by
  refine mart_sm_of_ae_real S.usual.2 ?_ (mart_Q_ae hx i l t)
  exact ((mart_coord_sm (martC_adapted hx t) i).mul
    (mart_coord_sm (martC_adapted hx t) l)).sub (mart_A_sm hx i l t)
theorem mart_Q_int (hx : IsSol S f u g τ x₀ x J) (i l : Fin n) (t : ℝ≥0) :
    Integrable (mart_Q S f u g τ x₀ x i l t) P :=
  ((((martC_memLp hx t).eval_piLp i).integrable_mul ((martC_memLp hx t).eval_piLp l)).sub
    (mart_A_int hx i l t)).congr (mart_Q_ae hx i l t).symm
theorem mart_Q_mart (hx : IsSol S f u g τ x₀ x J) (i l : Fin n) :
    Martingale (mart_Q S f u g τ x₀ x i l) S.𝓕 P := by
  refine ⟨mart_Q_sm hx i l, fun s t hst => ?_⟩
  have hM2 : ∀ t (j : Fin n), MemLp (fun ω => martC S f u τ x₀ x t ω j) 2 P := fun t j =>
    (martC_memLp hx t).eval_piLp j
  set Di : Ω → ℝ := fun ω => martC S f u τ x₀ x t ω i - martC S f u τ x₀ x s ω i with hDi_def
  set Dl : Ω → ℝ := fun ω => martC S f u τ x₀ x t ω l - martC S f u τ x₀ x s ω l with hDl_def
  have hDi : MemLp Di 2 P := (hM2 t i).sub (hM2 s i)
  have hDl : MemLp Dl 2 P := (hM2 t l).sub (hM2 s l)
  set Z1 : Ω → ℝ := fun ω => Di ω * Dl ω with hZ1
  set Z2 : Ω → ℝ := fun ω => martC S f u τ x₀ x s ω i * Dl ω with hZ2
  set Z3 : Ω → ℝ := fun ω => martC S f u τ x₀ x s ω l * Di ω with hZ3
  set Z4 : Ω → ℝ := fun ω => mart_A S g x i l t ω - mart_A S g x i l s ω with hZ4
  have i1 : Integrable Z1 P := hDi.integrable_mul hDl
  have i2 : Integrable Z2 P := (hM2 s i).integrable_mul hDl
  have i3 : Integrable Z3 P := (hM2 s l).integrable_mul hDi
  have i4 : Integrable Z4 P := (mart_A_int hx i l t).sub (mart_A_int hx i l s)
  have hZ : mart_Q S f u g τ x₀ x i l t =ᵐ[P]
      mart_Q S f u g τ x₀ x i l s + (Z1 + Z2 + Z3 - Z4) := by
    filter_upwards [mart_G_ae hx i l] with ω hω
    simp only [mart_Q, hω, if_true, Pi.add_apply, Pi.sub_apply, Z1, Z2, Z3, Z4, Di, Dl]
    ring
  have c2 : P[Z2|S.𝓕 s] =ᵐ[P] 0 :=
    mart_condExp_mul_incr (martC_martingale hx l) hst (mart_coord_sm (martC_adapted hx s) i) i2
  have c3 : P[Z3|S.𝓕 s] =ᵐ[P] 0 :=
    mart_condExp_mul_incr (martC_martingale hx i) hst (mart_coord_sm (martC_adapted hx s) l) i3
  have c1 : P[Z1|S.𝓕 s] =ᵐ[P] P[Z4|S.𝓕 s] := mart_cov_condExp hx i l hst
  refine (condExp_congr_ae hZ).trans ?_
  refine (condExp_add (mart_Q_int hx i l s) (((i1.add i2).add i3).sub i4) _).trans ?_
  rw [condExp_of_stronglyMeasurable (S.𝓕.le s) (mart_Q_sm hx i l s) (mart_Q_int hx i l s)]
  have e1 := condExp_sub (m := S.𝓕 s) ((i1.add i2).add i3) i4
  have e2 := condExp_add (m := S.𝓕 s) (i1.add i2) i3
  have e3 := condExp_add (m := S.𝓕 s) i1 i2
  filter_upwards [e1, e2, e3, c1, c2, c3] with ω e1 e2 e3 c1 c2 c3
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e1 e2 e3 c2 c3 ⊢
  rw [e1, e2, e3, c1, c2, c3]
  ring
theorem mart_stopped_memLp (hx : IsSol S f u g τ x₀ x J) {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ)
    (i : Fin n) (t : ℝ≥0) :
    MemLp (fun ω => martC S f u τ x₀ x (min t (σ ω)) ω i) 2 P := by
  obtain ⟨Sd, hSi, hS⟩ :=
    AvramDividend.Classical.avram_ga_a421_continuous_real_martingale_horizon_L2_maximal_integrable
      P S.𝓕 _ (martC_martingale hx i) (Eventually.of_forall (mart_coord_cont i)) t
      (((martC_memLp hx t).eval_piLp i).integrable_sq)
  have hm : AEStronglyMeasurable (fun ω => martC S f u τ x₀ x (min t (σ ω)) ω i) P :=
    (((mart_stopped_coord hx hσ i).1 t).mono (S.𝓕.le t)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine hSi.mono' (hm.pow 2) ?_
  filter_upwards [hS] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hω.2 _ (min_le_left _ _)
theorem mart_ioc_inter (a b c : ℝ≥0) :
    Set.Ioc (a : ℝ) b ∩ Set.Iic (c : ℝ) = Set.Ioc ((min a c : ℝ≥0) : ℝ) ((min b c : ℝ≥0) : ℝ) := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, NNReal.coe_min, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨min_lt_iff.2 (Or.inl h1), h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rcases min_lt_iff.1 h1 with h | h
    · exact ⟨⟨h, h2⟩, h3⟩
    · exact absurd h3 (not_le.2 h)
theorem mart_R_eq {i l : Fin n} {ω : Ω} (hω : ω ∈ mart_G S g x i l) {a b : ℝ≥0} (hab : a ≤ b)
    (c : ℝ≥0) :
    mart_A S g x i l (min b c) ω - mart_A S g x i l (min a c) ω =
      ∫ v in Set.Ioc (a : ℝ) b, (if v ≤ c then
        ∑ k, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i
          * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) l else 0) := by
  rw [mart_A_sub hω (min_le_min_right _ hab)]
  have hsub : Set.Ioc ((min a c : ℝ≥0) : ℝ) ((min b c : ℝ≥0) : ℝ) ⊆
      Set.Icc 0 ((min b c : ℝ≥0) : ℝ) := fun v hv =>
    ⟨(NNReal.coe_nonneg _).trans hv.1.le, hv.2⟩
  rw [← integral_finsetSum _ fun k _ => (hω k _).mono_set hsub]
  have e : ∀ v : ℝ, (if v ≤ c then
        ∑ k, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i
          * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) l else 0) =
      Set.indicator (Set.Iic (c : ℝ)) (fun v => ∑ k, mart_psi S g x k i l v.toNNReal ω) v := by
    intro v; simp only [Set.indicator_apply, Set.mem_Iic, mart_psi]
  rw [integral_congr_ae (Eventually.of_forall e), setIntegral_indicator measurableSet_Iic,
    mart_ioc_inter]
theorem mart_enorm_sq_eq (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ₑ ^ 2 = ∑ i, ENNReal.ofReal (w i * w i) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), mart_norm_sq,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  simp [sq]
theorem mart_ite_eq (p : Prop) [Decidable p] (w : Fin m → EuclideanSpace ℝ (Fin n)) :
    (if p then ∑ k, ‖w k‖ₑ ^ 2 else 0) =
      ∑ i, ENNReal.ofReal (if p then ∑ k, w k i * w k i else 0) := by
  split_ifs
  · simp only [mart_enorm_sq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_self_nonneg _)]
  · simp
theorem mart_ite_nonneg (p : Prop) [Decidable p] (w : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin n) : 0 ≤ (if p then ∑ k, w k i * w k i else 0) := by
  split_ifs
  · exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  · exact le_rfl
theorem mart_ite_intOn {i l : Fin n} {ω : Ω} (hω : ω ∈ mart_G S g x i l) (a b c : ℝ≥0) :
    IntegrableOn (fun v : ℝ => if v ≤ (c : ℝ) then
        ∑ k, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i
          * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) l else 0)
      (Set.Ioc (a : ℝ) b) := by
  have hsum : IntegrableOn (fun v : ℝ => ∑ k, mart_psi S g x k i l v.toNNReal ω)
      (Set.Ioc (a : ℝ) b) :=
    IntegrableOn.mono_set (integrable_finsetSum Finset.univ fun k _ => hω k b) fun v hv =>
      ⟨(NNReal.coe_nonneg a).trans hv.1.le, hv.2⟩
  refine (hsum.indicator (measurableSet_Iic (a := (c : ℝ)))).congr_fun (fun v _ => ?_)
    measurableSet_Ioc
  simp only [Set.indicator_apply, Set.mem_Iic, mart_psi]
theorem mart_R_int (hx : IsSol S f u g τ x₀ x J) {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ)
    {a b : ℝ≥0} (hab : a ≤ b) (i l : Fin n) :
    Integrable (fun ω => ∫ v in Set.Ioc (a : ℝ) b, (if v ≤ σ ω then
      ∑ k, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i
        * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) l else 0)) P := by
  have hQs := mart_stopped_mart (mart_Q_mart hx i l) (mart_Q_cont i l) hσ
  have h2 : ∀ (j : Fin n) (t : ℝ≥0), MemLp (fun ω => martC S f u τ x₀ x (min t (σ ω)) ω j) 2 P :=
    fun j t => mart_stopped_memLp hx hσ j t
  refine ((((h2 i b).integrable_mul (h2 l b)).sub ((h2 i a).integrable_mul (h2 l a))).sub
      ((hQs.integrable b).sub (hQs.integrable a))).congr ?_
  filter_upwards [mart_G_ae hx i l] with ω hω
  simp only [Pi.sub_apply, Pi.mul_apply, mart_Q, hω, if_true]
  rw [← mart_R_eq hω hab (σ ω)]
  ring
theorem martC_stopped_incr (hx : IsSol S f u g τ x₀ x J) {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ)
    {a b : ℝ≥0} (hab : a ≤ b) {Y : Ω → ℝ} (hY : StronglyMeasurable[S.𝓕 a] Y)
    (hYb : ∃ C, ∀ ω, |Y ω| ≤ C) (i : Fin n) :
    ∫ ω, Y ω * (martC S f u τ x₀ x (min b (σ ω)) ω - martC S f u τ x₀ x (min a (σ ω)) ω) i ∂P
      = 0 := by
  obtain ⟨C, hC⟩ := hYb
  simp only [PiLp.sub_apply]
  have hN := mart_stopped_coord hx hσ i
  refine mart_stopped_incr_gen hx hσ hab hY i ?_
  exact ((hN.integrable b).sub (hN.integrable a)).bdd_mul
    (hY.mono (S.𝓕.le a)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
theorem martC_stopped_cov (hx : IsSol S f u g τ x₀ x J) {σ : Ω → ℝ≥0} (hσ : IsStop S.𝓕 σ)
    {a b : ℝ≥0} (hab : a ≤ b) {Y : Ω → ℝ} (hY : StronglyMeasurable[S.𝓕 a] Y)
    (hYb : ∃ C, ∀ ω, |Y ω| ≤ C) (i l : Fin n) :
    ∫ ω, Y ω * ((martC S f u τ x₀ x (min b (σ ω)) ω - martC S f u τ x₀ x (min a (σ ω)) ω) i
        * (martC S f u τ x₀ x (min b (σ ω)) ω - martC S f u τ x₀ x (min a (σ ω)) ω) l) ∂P
      = ∫ ω, Y ω * (∫ v in Set.Ioc (a : ℝ) b,
          (if v ≤ σ ω then
            ∑ k, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i
              * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) l
           else 0)) ∂P := by
  obtain ⟨C, hC⟩ := hYb
  simp only [PiLp.sub_apply]
  have hYm : AEStronglyMeasurable Y P := (hY.mono (S.𝓕.le a)).aestronglyMeasurable
  have hYbd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ C :=
    Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω
  have hQs := mart_stopped_mart (mart_Q_mart hx i l) (mart_Q_cont i l) hσ
  have h2 : ∀ (j : Fin n) (t : ℝ≥0), MemLp (fun ω => martC S f u τ x₀ x (min t (σ ω)) ω j) 2 P :=
    fun j t => mart_stopped_memLp hx hσ j t
  set R : Ω → ℝ := fun ω => ∫ v in Set.Ioc (a : ℝ) b, (if v ≤ σ ω then
      ∑ k, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) i
        * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) l else 0) with hRdef
  have hRae : R =ᵐ[P] fun ω =>
      (martC S f u τ x₀ x (min b (σ ω)) ω i * martC S f u τ x₀ x (min b (σ ω)) ω l -
        martC S f u τ x₀ x (min a (σ ω)) ω i * martC S f u τ x₀ x (min a (σ ω)) ω l) -
      (mart_Q S f u g τ x₀ x i l (min b (σ ω)) ω - mart_Q S f u g τ x₀ x i l (min a (σ ω)) ω) := by
    filter_upwards [mart_G_ae hx i l] with ω hω
    simp only [hRdef, mart_Q, hω, if_true]
    rw [← mart_R_eq hω hab (σ ω)]
    ring
  have hRi : Integrable R P :=
    ((((h2 i b).integrable_mul (h2 l b)).sub ((h2 i a).integrable_mul (h2 l a))).sub
      ((hQs.integrable b).sub (hQs.integrable a))).congr hRae.symm
  have iQ : Integrable (fun ω => Y ω * (mart_Q S f u g τ x₀ x i l (min b (σ ω)) ω -
      mart_Q S f u g τ x₀ x i l (min a (σ ω)) ω)) P :=
    ((hQs.integrable b).sub (hQs.integrable a)).bdd_mul hYm hYbd
  have iR : Integrable (fun ω => Y ω * R ω) P := hRi.bdd_mul hYm hYbd
  have i1 : Integrable (fun ω => Y ω * martC S f u τ x₀ x (min a (σ ω)) ω i *
      (martC S f u τ x₀ x (min b (σ ω)) ω l - martC S f u τ x₀ x (min a (σ ω)) ω l)) P :=
    (((h2 i a).integrable_mul ((h2 l b).sub (h2 l a))).bdd_mul hYm hYbd).congr
      (Eventually.of_forall fun ω => (mul_assoc _ _ _).symm)
  have i2 : Integrable (fun ω => Y ω * martC S f u τ x₀ x (min a (σ ω)) ω l *
      (martC S f u τ x₀ x (min b (σ ω)) ω i - martC S f u τ x₀ x (min a (σ ω)) ω i)) P :=
    (((h2 l a).integrable_mul ((h2 i b).sub (h2 i a))).bdd_mul hYm hYbd).congr
      (Eventually.of_forall fun ω => (mul_assoc _ _ _).symm)
  have z0 : ∫ ω, Y ω * (mart_Q S f u g τ x₀ x i l (min b (σ ω)) ω -
      mart_Q S f u g τ x₀ x i l (min a (σ ω)) ω) ∂P = 0 :=
    mart_mart_int_zero hQs hab hY iQ
  have z1 : ∫ ω, Y ω * martC S f u τ x₀ x (min a (σ ω)) ω i *
      (martC S f u τ x₀ x (min b (σ ω)) ω l - martC S f u τ x₀ x (min a (σ ω)) ω l) ∂P = 0 :=
    mart_stopped_incr_gen hx hσ hab (hY.mul ((mart_stopped_coord hx hσ i).1 a)) l i1
  have z2 : ∫ ω, Y ω * martC S f u τ x₀ x (min a (σ ω)) ω l *
      (martC S f u τ x₀ x (min b (σ ω)) ω i - martC S f u τ x₀ x (min a (σ ω)) ω i) ∂P = 0 :=
    mart_stopped_incr_gen hx hσ hab (hY.mul ((mart_stopped_coord hx hσ l).1 a)) i i2
  have hid : (fun ω => Y ω * ((martC S f u τ x₀ x (min b (σ ω)) ω i -
      martC S f u τ x₀ x (min a (σ ω)) ω i) * (martC S f u τ x₀ x (min b (σ ω)) ω l -
      martC S f u τ x₀ x (min a (σ ω)) ω l))) =ᵐ[P] fun ω =>
      ((Y ω * (mart_Q S f u g τ x₀ x i l (min b (σ ω)) ω -
        mart_Q S f u g τ x₀ x i l (min a (σ ω)) ω) + Y ω * R ω) -
      Y ω * martC S f u τ x₀ x (min a (σ ω)) ω i *
        (martC S f u τ x₀ x (min b (σ ω)) ω l - martC S f u τ x₀ x (min a (σ ω)) ω l)) -
      Y ω * martC S f u τ x₀ x (min a (σ ω)) ω l *
        (martC S f u τ x₀ x (min b (σ ω)) ω i - martC S f u τ x₀ x (min a (σ ω)) ω i) := by
    filter_upwards [hRae] with ω hω
    rw [hω]
    ring
  have iQR : Integrable (fun ω => Y ω * (mart_Q S f u g τ x₀ x i l (min b (σ ω)) ω -
      mart_Q S f u g τ x₀ x i l (min a (σ ω)) ω) + Y ω * R ω) P := iQ.add iR
  have iQR1 : Integrable (fun ω => (Y ω * (mart_Q S f u g τ x₀ x i l (min b (σ ω)) ω -
      mart_Q S f u g τ x₀ x i l (min a (σ ω)) ω) + Y ω * R ω) -
      Y ω * martC S f u τ x₀ x (min a (σ ω)) ω i *
        (martC S f u τ x₀ x (min b (σ ω)) ω l - martC S f u τ x₀ x (min a (σ ω)) ω l)) P :=
    iQR.sub i1
  rw [integral_congr_ae hid, integral_sub iQR1 i2, integral_sub iQR i1,
    integral_add iQ iR, z0, z1, z2]
  ring
theorem martC_stopped_isometry (hx : IsSol S f u g τ x₀ x J) {σ : Ω → ℝ≥0}
    (hσ : IsStop S.𝓕 σ) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫⁻ ω, ‖martC S f u τ x₀ x (min b (σ ω)) ω - martC S f u τ x₀ x (min a (σ ω)) ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∫⁻ v in Set.Ioc (a : ℝ) b,
        (if v ≤ σ ω then ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2
         else 0) ∂volume ∂P := by
  have h2 : ∀ (j : Fin n) (t : ℝ≥0), MemLp (fun ω => martC S f u τ x₀ x (min t (σ ω)) ω j) 2 P :=
    fun j t => mart_stopped_memLp hx hσ j t
  have hI : ∀ j : Fin n, Integrable (fun ω =>
      (martC S f u τ x₀ x (min b (σ ω)) ω j - martC S f u τ x₀ x (min a (σ ω)) ω j) *
      (martC S f u τ x₀ x (min b (σ ω)) ω j - martC S f u τ x₀ x (min a (σ ω)) ω j)) P :=
    fun j => ((h2 j b).sub (h2 j a)).integrable_mul ((h2 j b).sub (h2 j a))
  have hcov : ∀ j : Fin n, ∫ ω,
      (martC S f u τ x₀ x (min b (σ ω)) ω j - martC S f u τ x₀ x (min a (σ ω)) ω j) *
      (martC S f u τ x₀ x (min b (σ ω)) ω j - martC S f u τ x₀ x (min a (σ ω)) ω j) ∂P =
      ∫ ω, (∫ v in Set.Ioc (a : ℝ) b, (if v ≤ σ ω then
        ∑ k, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) j
          * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) j else 0)) ∂P := by
    intro j
    have := martC_stopped_cov hx hσ hab (Y := fun _ => 1) stronglyMeasurable_const
      ⟨1, fun _ => by simp⟩ j j
    simpa only [PiLp.sub_apply, one_mul] using this
  have hL : ∀ ω, ‖martC S f u τ x₀ x (min b (σ ω)) ω - martC S f u τ x₀ x (min a (σ ω)) ω‖ₑ ^ 2 =
      ∑ j, ENNReal.ofReal
        ((martC S f u τ x₀ x (min b (σ ω)) ω j - martC S f u τ x₀ x (min a (σ ω)) ω j) *
        (martC S f u τ x₀ x (min b (σ ω)) ω j - martC S f u τ x₀ x (min a (σ ω)) ω j)) := by
    intro ω; rw [mart_enorm_sq_eq]; simp only [PiLp.sub_apply]
  rw [lintegral_congr hL, lintegral_finsetSum' _ fun j _ => (hI j).aemeasurable.ennreal_ofReal]
  have hR : ∀ᵐ ω ∂P, (∫⁻ v in Set.Ioc (a : ℝ) b,
      (if v ≤ σ ω then ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2
       else 0) ∂volume) = ∑ j, ENNReal.ofReal (∫ v in Set.Ioc (a : ℝ) b, (if v ≤ σ ω then
        ∑ k, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) j
          * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) j else 0)) := by
    filter_upwards [ae_all_iff.2 fun j => mart_G_ae hx j j] with ω hω
    have e1 : ∀ v : ℝ, (if v ≤ σ ω then
        ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 else 0) =
        ∑ j, ENNReal.ofReal (if v ≤ σ ω then
          ∑ k, (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) j
            * (g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k) j else 0) := fun v =>
      mart_ite_eq (v ≤ σ ω) (fun k => g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k)
    rw [lintegral_congr e1,
      lintegral_finsetSum' _ fun j _ => (mart_ite_intOn (hω j) a b (σ ω)).aemeasurable.ennreal_ofReal]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (mart_ite_intOn (hω j) a b (σ ω))
      (Eventually.of_forall fun v => mart_ite_nonneg _ _ j)).symm
  rw [lintegral_congr_ae hR, lintegral_finsetSum' _ fun j _ =>
    (mart_R_int hx hσ hab j j).aemeasurable.ennreal_ofReal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hI j)
    (Eventually.of_forall fun ω => mul_self_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (mart_R_int hx hσ hab j j)
    (Eventually.of_forall fun ω => setIntegral_nonneg measurableSet_Ioc fun v _ =>
      mart_ite_nonneg _ _ j), hcov j]
theorem martC_isometry (hx : IsSol S f u g τ x₀ x J) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫⁻ ω, ‖martC S f u τ x₀ x b ω - martC S f u τ x₀ x a ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∫⁻ v in Set.Ioc (a : ℝ) b,
        ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 ∂volume ∂P := by
  have hσ : IsStop S.𝓕 (fun _ : Ω => b) := fun t => by
    by_cases h : b ≤ t
    · simp [h]
    · simp [h]
  have h := martC_stopped_isometry hx hσ hab
  simp only [min_self, min_eq_left hab] at h
  rw [h]
  refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  simp [hv.2]
def mart_shift (𝓕 : Filtration ℝ≥0 mΩ) (a : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq s := 𝓕 (a + s)
  mono' _ _ hst := 𝓕.mono (add_le_add_right hst a)
  le' s := 𝓕.le (a + s)
theorem mart_shift_mart (hx : IsSol S f u g τ x₀ x J) (a : ℝ≥0) (i : Fin n) :
    Martingale (fun s ω => martC S f u τ x₀ x (a + s) ω i - martC S f u τ x₀ x a ω i)
      (mart_shift S.𝓕 a) P := by
  have hM := martC_martingale hx i
  have hsa : ∀ s : ℝ≥0, StronglyMeasurable[S.𝓕 (a + s)]
      (fun ω => martC S f u τ x₀ x a ω i) := fun s => (hM.1 a).mono (S.𝓕.mono le_self_add)
  refine ⟨fun s => (hM.1 (a + s)).sub (hsa s), fun s t hst => ?_⟩
  show P[fun ω => martC S f u τ x₀ x (a + t) ω i - martC S f u τ x₀ x a ω i|S.𝓕 (a + s)]
    =ᵐ[P] fun ω => martC S f u τ x₀ x (a + s) ω i - martC S f u τ x₀ x a ω i
  have h1 := hM.2 (a + s) (a + t) (add_le_add_right hst a)
  have h2 := condExp_sub (m := S.𝓕 (a + s)) (hM.integrable (a + t)) (hM.integrable a)
  rw [condExp_of_stronglyMeasurable (S.𝓕.le _) (hsa s) (hM.integrable a)] at h2
  filter_upwards [h1, h2] with ω h1 h2
  rw [show (fun ω => martC S f u τ x₀ x (a + t) ω i - martC S f u τ x₀ x a ω i) =
    (fun ω => martC S f u τ x₀ x (a + t) ω i) - fun ω => martC S f u τ x₀ x a ω i from rfl, h2]
  simp only [Pi.sub_apply]
  rw [h1]
theorem mart_dyadic (hx : IsSol S f u g τ x₀ x J) {a b : ℝ≥0} (hab : a ≤ b) (k : ℕ) :
    ∫⁻ ω, ⨆ j : Fin (2 ^ k + 1), ‖martC S f u τ x₀ x (a + ((j : ℕ) : ℝ≥0) * (b - a) / 2 ^ k) ω -
      martC S f u τ x₀ x a ω‖ₑ ^ 2 ∂P ≤
      4 * ∫⁻ ω, ‖martC S f u τ x₀ x b ω - martC S f u τ x₀ x a ω‖ₑ ^ 2 ∂P := by
  set T := b - a with hT
  have hbT : a + T = b := add_tsub_cancel_of_le hab
  have hA := fun i : Fin n =>
    AvramDividend.Classical.avram_ga_a424_continuous_martingale_dyadic_discrete_L2_maximal P
      (mart_shift S.𝓕 a) _ (mart_shift_mart hx a i)
      (Eventually.of_forall fun ω =>
        ((mart_coord_cont i ω).comp (continuous_const_add a)).sub continuous_const) T
      ((((martC_memLp hx (a + T)).eval_piLp i).sub ((martC_memLp hx a).eval_piLp i)).integrable_sq)
      k
  have hnn : ∀ (i : Fin n) ω, 0 ≤ (Finset.range (2 ^ k + 1)).sup' (by simp) (fun j =>
      (martC S f u τ x₀ x (a + (j : ℝ≥0) * T / (2 ^ k : ℝ≥0)) ω i -
        martC S f u τ x₀ x a ω i) ^ 2) := fun i ω =>
    (sq_nonneg _).trans (Finset.le_sup' (fun j : ℕ =>
      (martC S f u τ x₀ x (a + (j : ℝ≥0) * T / (2 ^ k : ℝ≥0)) ω i -
        martC S f u τ x₀ x a ω i) ^ 2) (Finset.mem_range.2 (Nat.succ_pos _)))
  have hpt : ∀ ω, (⨆ j : Fin (2 ^ k + 1), ‖martC S f u τ x₀ x (a + ((j : ℕ) : ℝ≥0) * T / 2 ^ k) ω -
      martC S f u τ x₀ x a ω‖ₑ ^ 2) ≤ ∑ i, ENNReal.ofReal
        ((Finset.range (2 ^ k + 1)).sup' (by simp) (fun j =>
          (martC S f u τ x₀ x (a + (j : ℝ≥0) * T / (2 ^ k : ℝ≥0)) ω i -
            martC S f u τ x₀ x a ω i) ^ 2)) := by
    intro ω
    refine iSup_le fun j => ?_
    rw [mart_enorm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_
    rw [PiLp.sub_apply, ← sq]
    exact Finset.le_sup' (fun j : ℕ =>
      (martC S f u τ x₀ x (a + (j : ℝ≥0) * T / (2 ^ k : ℝ≥0)) ω i -
        martC S f u τ x₀ x a ω i) ^ 2) (Finset.mem_range.2 j.2)
  have hI2 : ∀ i : Fin n, Integrable (fun ω =>
      (martC S f u τ x₀ x b ω - martC S f u τ x₀ x a ω) i *
      (martC S f u τ x₀ x b ω - martC S f u τ x₀ x a ω) i) P := fun i =>
    ((martC_memLp hx b).sub (martC_memLp hx a)).eval_piLp i |>.integrable_mul
      (((martC_memLp hx b).sub (martC_memLp hx a)).eval_piLp i)
  calc _ ≤ ∫⁻ ω, ∑ i, ENNReal.ofReal
        ((Finset.range (2 ^ k + 1)).sup' (by simp) (fun j =>
          (martC S f u τ x₀ x (a + (j : ℝ≥0) * T / (2 ^ k : ℝ≥0)) ω i -
            martC S f u τ x₀ x a ω i) ^ 2)) ∂P := lintegral_mono hpt
    _ = ∑ i, ENNReal.ofReal (∫ ω,
        (Finset.range (2 ^ k + 1)).sup' (by simp) (fun j =>
          (martC S f u τ x₀ x (a + (j : ℝ≥0) * T / (2 ^ k : ℝ≥0)) ω i -
            martC S f u τ x₀ x a ω i) ^ 2) ∂P) := by
      rw [lintegral_finsetSum' _ fun i _ => (hA i).1.aemeasurable.ennreal_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (ofReal_integral_eq_lintegral_ofReal (hA i).1
        (Eventually.of_forall fun ω => hnn i ω)).symm
    _ ≤ ∑ i : Fin n, ENNReal.ofReal (4 * ∫ ω,
        (martC S f u τ x₀ x (a + T) ω i - martC S f u τ x₀ x a ω i) ^ 2 ∂P) :=
      Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (hA i).2
    _ = 4 * ∫⁻ ω, ‖martC S f u τ x₀ x b ω - martC S f u τ x₀ x a ω‖ₑ ^ 2 ∂P := by
      rw [lintegral_congr fun ω => mart_enorm_sq_eq _,
        lintegral_finsetSum' _ fun i _ => (hI2 i).aemeasurable.ennreal_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hbT,
        ofReal_integral_eq_lintegral_ofReal ((hI2 i).congr (Eventually.of_forall fun ω => by
          simp only [PiLp.sub_apply, sq]))
          (Eventually.of_forall fun ω => sq_nonneg _)]
      congr 1
      refine lintegral_congr fun ω => ?_
      simp only [PiLp.sub_apply, sq]
theorem martC_maximal (hx : IsSol S f u g τ x₀ x J) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫⁻ ω, ⨆ t ∈ Set.Icc a b, ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x a ω‖ₑ ^ 2 ∂P ≤
      4 * ∫⁻ ω, ‖martC S f u τ x₀ x b ω - martC S f u τ x₀ x a ω‖ₑ ^ 2 ∂P := by
  set T := b - a with hT
  have hmeasM : ∀ t, Measurable fun ω => ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x a ω‖ₑ ^ 2 :=
    fun t => (((martC_adapted hx t).mono (S.𝓕.le t)).sub
      ((martC_adapted hx a).mono (S.𝓕.le a))).enorm.pow_const 2
  set D : ℕ → Ω → ℝ≥0∞ := fun k ω => ⨆ j : Fin (2 ^ k + 1),
    ‖martC S f u τ x₀ x (a + ((j : ℕ) : ℝ≥0) * T / 2 ^ k) ω - martC S f u τ x₀ x a ω‖ₑ ^ 2
    with hD
  have hDm : ∀ k, Measurable (D k) := fun k => Measurable.iSup fun j => hmeasM _
  have hpt : ∀ ω, (⨆ t ∈ Set.Icc a b,
      ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x a ω‖ₑ ^ 2) ≤ liminf (fun k => D k ω) atTop := by
    intro ω
    refine iSup₂_le fun t ht => ?_
    rcases eq_zero_or_pos T with hT0 | hT0
    · have hta : t = a := le_antisymm (by
        have := ht.2; rw [← add_tsub_cancel_of_le hab, ← hT, hT0, add_zero] at this
        exact this) ht.1
      rw [hta, sub_self, enorm_zero]; simp
    set s := t - a with hs
    have hsT : s ≤ T := tsub_le_tsub_right ht.2 a
    set jk : ℕ → ℕ := fun k => ⌊s * 2 ^ k / T⌋₊ with hjk
    have hj1 : ∀ k, jk k < 2 ^ k + 1 := fun k => Nat.lt_succ_of_le (Nat.floor_le_of_le (by
      rw [div_le_iff₀ hT0]
      calc s * 2 ^ k ≤ T * 2 ^ k := mul_le_mul_left hsT _
        _ = ((2 ^ k : ℕ) : ℝ≥0) * T := by push_cast; ring))
    have hup : ∀ k, ((jk k : ℕ) : ℝ≥0) * T / 2 ^ k ≤ s := fun k => by
      have h1 : ((jk k : ℕ) : ℝ≥0) ≤ s * 2 ^ k / T := Nat.floor_le (bot_le)
      rw [div_le_iff₀ (by positivity)]
      calc ((jk k : ℕ) : ℝ≥0) * T ≤ s * 2 ^ k / T * T := mul_le_mul_left h1 _
        _ = s * 2 ^ k := div_mul_cancel₀ _ hT0.ne'
    have hlow : ∀ k, s - T / 2 ^ k ≤ ((jk k : ℕ) : ℝ≥0) * T / 2 ^ k := fun k => by
      have h1 : s * 2 ^ k / T < ((jk k : ℕ) : ℝ≥0) + 1 := Nat.lt_floor_add_one _
      rw [tsub_le_iff_right]
      have h2 : s * 2 ^ k < (((jk k : ℕ) : ℝ≥0) + 1) * T := by
        rwa [div_lt_iff₀ hT0] at h1
      have h3 : s < (((jk k : ℕ) : ℝ≥0) + 1) * T / 2 ^ k := by
        rw [lt_div_iff₀ (by positivity)]; exact h2
      calc s ≤ (((jk k : ℕ) : ℝ≥0) + 1) * T / 2 ^ k := h3.le
        _ = ((jk k : ℕ) : ℝ≥0) * T / 2 ^ k + T / 2 ^ k := by rw [add_mul, one_mul, add_div]
    have hT2 : Tendsto (fun k : ℕ => T / 2 ^ k) atTop (𝓝 0) := by
      have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)).const_mul T
      simp only [mul_zero] at this
      refine this.congr fun k => ?_
      rw [inv_pow, div_eq_mul_inv]
    have hconv : Tendsto (fun k : ℕ => ((jk k : ℕ) : ℝ≥0) * T / 2 ^ k) atTop (𝓝 s) := by
      have hl : Tendsto (fun k : ℕ => s - T / 2 ^ k) atTop (𝓝 s) := by
        have := (tendsto_const_nhds (x := s)).sub hT2
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup
    have hconv' : Tendsto (fun k : ℕ => a + ((jk k : ℕ) : ℝ≥0) * T / 2 ^ k) atTop (𝓝 t) := by
      have := (tendsto_const_nhds (x := a)).add hconv
      rwa [hs, add_tsub_cancel_of_le ht.1] at this
    have hcont : Continuous fun r : ℝ≥0 =>
        ‖martC S f u τ x₀ x r ω - martC S f u τ x₀ x a ω‖ₑ ^ 2 :=
      (ENNReal.continuous_pow 2).comp ((martC_cont ω).sub continuous_const).enorm
    have htend := (hcont.tendsto t).comp hconv'
    have hle : ∀ k, ‖martC S f u τ x₀ x (a + ((jk k : ℕ) : ℝ≥0) * T / 2 ^ k) ω -
        martC S f u τ x₀ x a ω‖ₑ ^ 2 ≤ D k ω := fun k =>
      le_iSup (fun j : Fin (2 ^ k + 1) =>
        ‖martC S f u τ x₀ x (a + ((j : ℕ) : ℝ≥0) * T / 2 ^ k) ω - martC S f u τ x₀ x a ω‖ₑ ^ 2)
        ⟨jk k, hj1 k⟩
    calc ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x a ω‖ₑ ^ 2
        = liminf (fun k => ‖martC S f u τ x₀ x (a + ((jk k : ℕ) : ℝ≥0) * T / 2 ^ k) ω -
          martC S f u τ x₀ x a ω‖ₑ ^ 2) atTop := htend.liminf_eq.symm
      _ ≤ liminf (fun k => D k ω) atTop := liminf_le_liminf (Eventually.of_forall hle)
  calc _ ≤ ∫⁻ ω, liminf (fun k => D k ω) atTop ∂P := lintegral_mono hpt
    _ ≤ liminf (fun k => ∫⁻ ω, D k ω ∂P) atTop := lintegral_liminf_le hDm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun k => mart_dyadic hx hab k)
end Mart
end You2015.Asymp.Lib


