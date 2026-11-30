-- Prove2me | Definitions.hex_a0.hex_67.Def_Avram2004_EXL_U03
-- name    : Avram2004_EXL_U03
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:50:07.135939+00:00
-- url     : https://prove2.me/theorems/a067389b-7e97-498c-89f8-de2a2b6291bc
-- title:
--   Spectrally negative Lévy library, unit 03
-- statement:
--   Unit 03 of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_c9.hex_84.Def_Avram2004_EXL_U02
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

namespace Avram2004.Markov92562e40

open Filter Topology

lemma exists_rat_window (f : ℝ≥0 → ℝ) {t : ℝ≥0} (hrc : ContinuousWithinAt f (Set.Ici t) t)
    {U : Set ℝ} (hU : IsOpen U) (ht : f t ∈ U) {s : ℝ≥0} (hts : t < s) :
    ∃ q : ℚ, t ≤ Real.toNNReal q ∧ Real.toNNReal q < s ∧ f (Real.toNNReal q) ∈ U := by
  have hev : ∀ᶠ r in 𝓝[≥] t, f r ∈ U := hrc.eventually (hU.mem_nhds ht)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have hlt : (t : ℝ) < ((min u s : ℝ≥0) : ℝ) := by exact_mod_cast lt_min hu hts
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
  have hqe : ((Real.toNNReal q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
  have h1 : t ≤ Real.toNNReal q := by rw [← NNReal.coe_le_coe, hqe]; exact hq1.le
  have h2 : Real.toNNReal q < min u s := by rw [← NNReal.coe_lt_coe, hqe]; exact hq2
  exact ⟨q, h1, lt_of_lt_of_le h2 (min_le_right _ _),
    hsub ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩⟩

lemma antitone_of_rat (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t)
    (H : ∀ e d : ℚ, Real.toNNReal e ≤ Real.toNNReal d →
      f (Real.toNNReal d) ≤ f (Real.toNNReal e)) : Antitone f := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd1, -, hd3⟩ := exists_rat_window f (hrc t) (isOpen_Ioi (a := (f s + f t) / 2))
    (show f t ∈ Set.Ioi ((f s + f t) / 2) by rw [Set.mem_Ioi]; linarith) (lt_add_one t)
  obtain ⟨e, -, he2, he3⟩ := exists_rat_window f (hrc s) (isOpen_Iio (a := (f s + f t) / 2))
    (show f s ∈ Set.Iio ((f s + f t) / 2) by rw [Set.mem_Iio]; linarith) (lt_of_lt_of_le hlt hd1)
  have h := H e d he2.le
  rw [Set.mem_Ioi] at hd3
  rw [Set.mem_Iio] at he3
  linarith

theorem exceed_one_pos {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) :
    P {ω | ∃ u, 1 < X u ω} ≠ 0 := by
  have hXL := hX.isSNLevy
  intro h1
  have hp : ∀ n : ℕ, P {ω | ∃ u, ((1 : ℝ) / 2) ^ n < X u ω} = 0 := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      have hm := sup_mult 𝓕 P X hX (a := ((1 : ℝ) / 2) ^ (n + 1)) (b := ((1 : ℝ) / 2) ^ (n + 1))
        (by positivity) (by positivity)
      have he : ((1 : ℝ) / 2) ^ (n + 1) + ((1 : ℝ) / 2) ^ (n + 1) = ((1 : ℝ) / 2) ^ n := by
        rw [pow_succ]; ring
      rw [he, ih] at hm
      exact mul_self_eq_zero.mp hm.symm
  have h0 : P {ω | ∃ u, 0 < X u ω} = 0 := by
    have : {ω | ∃ u, 0 < X u ω} = ⋃ n : ℕ, {ω | ∃ u, ((1 : ℝ) / 2) ^ n < X u ω} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hu (by norm_num : (1 : ℝ) / 2 < 1)
        exact ⟨n, u, hn⟩
      · rintro ⟨n, u, hu⟩
        exact ⟨u, lt_trans (by positivity) hu⟩
    rw [this]
    exact measure_iUnion_null hp
  have hle : ∀ t : ℝ≥0, P {ω | 0 < X t ω} = 0 := fun t =>
    measure_mono_null (fun ω (hω : 0 < X t ω) => (⟨t, hω⟩ : ∃ u, 0 < X u ω)) h0
  have hinc : ∀ s t : ℝ≥0, ∀ᵐ ω ∂P, X (s + t) ω ≤ X s ω := by
    intro s t
    have hmeq := (hXL.stationary_increments s t).measure_mem_eq (measurableSet_Ioi (a := (0 : ℝ)))
    rw [ae_iff]
    have hset : {ω | ¬ X (s + t) ω ≤ X s ω} = (fun ω => X (s + t) ω - X s ω) ⁻¹' Set.Ioi 0 := by
      ext ω
      simp [sub_pos]
    rw [hset, hmeq]
    exact hle t
  apply hXL.not_ae_antitone
  have hall : ∀ᵐ ω ∂P, ∀ e d : ℚ, Real.toNNReal e ≤ Real.toNNReal d →
      X (Real.toNNReal d) ω ≤ X (Real.toNNReal e) ω := by
    rw [ae_all_iff]
    intro e
    rw [ae_all_iff]
    intro d
    by_cases hed : Real.toNNReal e ≤ Real.toNNReal d
    · filter_upwards [hinc (Real.toNNReal e) (Real.toNNReal d - Real.toNNReal e)] with ω hω _
      rwa [add_tsub_cancel_of_le hed] at hω
    · exact Eventually.of_forall fun ω h => absurd h hed
  filter_upwards [hall] with ω hω
  exact antitone_of_rat _ (hXL.right_continuous ω) hω

theorem laplace_pos {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (q : ℝ) : 0 < ∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P := by
  have hXL := hX.isSNLevy
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff (measurable_expPass hXL q 1)] at h0
  have h2 : ∀ᵐ ω ∂(P.restrict {ω | ∃ u, 1 < X u ω}), False :=
    h0.mono fun ω hω => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hω
  have h3 := ae_iff.mp h2
  simp only [not_false_eq_true, Set.setOf_true, Measure.restrict_apply_univ] at h3
  exact exceed_one_pos 𝓕 P X hX h3

noncomputable def kap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (q : ℝ) : ℝ :=
  -Real.log (∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P).toReal

lemma laplace_eq_kap {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P = ENNReal.ofReal (Real.exp (-(kap P X q))) := by
  have hpos := laplace_pos 𝓕 P X hX q
  have hle : ∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P ≤ 1 :=
    setLIntegral_expPass_le_one P X hq 1 _
  have hne : ∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle
  unfold kap
  rw [neg_neg, Real.exp_log (ENNReal.toReal_pos hpos.ne' hne), ENNReal.ofReal_toReal hne]

lemma kap_pos {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : 0 < kap P X q := by
  have hpos := laplace_pos 𝓕 P X hX q
  have hlt := laplace_lt_one P hX.isSNLevy hq
  have hne : ∫⁻ ω in {ω | ∃ u, 1 < X u ω}, expPass X q 1 ω ∂P ≠ ⊤ :=
    ne_top_of_lt (hlt.trans ENNReal.one_lt_top)
  unfold kap
  rw [neg_pos]
  exact Real.log_neg (ENNReal.toReal_pos hpos.ne' hne)
    (ENNReal.toReal_lt_of_lt_ofReal (by rwa [ENNReal.ofReal_one]))

lemma time_mgf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {θ : ℝ} (hθ : 0 ≤ θ) (q : ℝ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X (Real.toNNReal t) ω)) ∂P =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * t))) *
        ENNReal.ofReal (Real.exp (t * Shared.psi P X θ)) := by
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [mgf_exp 𝓕 P X hX hθ, Real.coe_toNNReal _ (le_of_lt ht)]

lemma level_kap {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (θ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * x)) *
        ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (θ * Real.exp (θ * x)) *
        ENNReal.ofReal (Real.exp (-(kap P X q))) ^ x := by
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  rw [laplace_rpow 𝓕 P X hX hq hx, laplace_eq_kap 𝓕 P X hX hq]

theorem wh_closed {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθ : 0 ≤ θ) (hθκ : θ < kap P X q) :
    ENNReal.ofReal (q - Shared.psi P X θ)⁻¹ =
      (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) *
          ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P) *
        (1 + ENNReal.ofReal (θ * (kap P X q - θ)⁻¹)) ∧ Shared.psi P X θ < q := by
  have h := wh_identity 𝓕 P X hX hθ hq
  rw [time_mgf 𝓕 P X hX hθ, level_kap 𝓕 P X hX θ hq.le, level_integral_lt hθ hθκ] at h
  have hψ : Shared.psi P X θ < q := by
    by_contra hc
    push Not at hc
    rw [time_integral_top hc] at h
    exact (ENNReal.mul_ne_top (rho_ne_top P X hq θ)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)) h.symm
  rw [time_integral_lt hψ] at h
  exact ⟨h, hψ⟩

theorem psi_ge_of_kap_le {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {θ : ℝ} (hκθ : kap P X q ≤ θ) : q ≤ Shared.psi P X θ := by
  have hθ : 0 < θ := lt_of_lt_of_le (kap_pos 𝓕 P X hX hq) hκθ
  have h := wh_identity 𝓕 P X hX hθ.le hq
  rw [time_mgf 𝓕 P X hX hθ.le, level_kap 𝓕 P X hX θ hq.le, level_integral_top hθ hκθ,
    add_top, ENNReal.mul_top (rho_pos P hX.isSNLevy hθ.le q).ne'] at h
  by_contra hc
  push Not at hc
  rw [time_integral_lt hc] at h
  exact ENNReal.ofReal_ne_top h

lemma integrable_exp_X1 {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {θ : ℝ} (hθ : 0 ≤ θ) : Integrable (fun ω => Real.exp (θ * X 1 ω)) P := by
  have h := mgf_exp 𝓕 P X hX hθ 1
  have hfin : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X 1 ω)) ∂P ≠ ⊤ := by
    rw [h]; exact ENNReal.ofReal_ne_top
  refine ⟨(Real.measurable_exp.comp (measurable_const.mul
    (hX.isSNLevy.measurable 1))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
  exact lt_top_iff_ne_top.2 hfin

lemma Ioi_subset_interior {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) :
    Set.Ioi (0 : ℝ) ⊆ interior (integrableExpSet (X 1) P) :=
  interior_maximal (fun θ hθ => integrable_exp_X1 𝓕 P X hX (le_of_lt hθ)) isOpen_Ioi

lemma psi_analytic {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) :
    AnalyticOnNhd ℝ (Shared.psi P X) (Set.Ioi 0) := by
  have hpsi : Shared.psi P X = cgf (X 1) P := rfl
  rw [hpsi]
  exact fun θ hθ => analyticAt_cgf (Ioi_subset_interior 𝓕 P X hX hθ)

lemma psi_convexOn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) :
    ConvexOn ℝ (Set.Ioi 0) (Shared.psi P X) := by
  have hA := psi_analytic 𝓕 P X hX
  have hpsi : Shared.psi P X = cgf (X 1) P := rfl
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hA.continuousOn ?_ ?_ ?_
  · rw [interior_Ioi]; exact hA.differentiableOn
  · rw [interior_Ioi]; exact hA.deriv.differentiableOn
  · intro x hx
    rw [interior_Ioi] at hx
    rw [← iteratedDeriv_eq_iterate, hpsi,
      iteratedDeriv_two_cgf_eq_integral (Ioi_subset_interior 𝓕 P X hX hx)]
    exact div_nonneg (integral_nonneg fun ω => by positivity) mgf_nonneg

theorem psi_lt_iff {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθ : 0 ≤ θ) : Shared.psi P X θ < q ↔ θ < kap P X q := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact absurd (psi_ge_of_kap_le 𝓕 P X hX hq hc) (not_le.mpr h)
  · intro h
    exact (wh_closed 𝓕 P X hX hq hθ h).2

theorem psi_kap {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : Shared.psi P X (kap P X q) = q := by
  have hκ := kap_pos 𝓕 P X hX hq
  refine le_antisymm ?_ (psi_ge_of_kap_le 𝓕 P X hX hq le_rfl)
  have hc : ContinuousAt (Shared.psi P X) (kap P X q) := (psi_analytic 𝓕 P X hX _ hκ).continuousAt
  have ht : Tendsto (Shared.psi P X) (𝓝[<] (kap P X q)) (𝓝 (Shared.psi P X (kap P X q))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[<] (kap P X q), Shared.psi P X θ ≤ q :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hκ) fun θ hθ =>
      ((psi_lt_iff 𝓕 P X hX hq hθ.1.le).2 hθ.2).le
  exact le_of_tendsto ht hev

theorem psi_gt_of_kap_lt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {θ : ℝ} (hκθ : kap P X q < θ) : q < Shared.psi P X θ := by
  have hκ := kap_pos 𝓕 P X hX hq
  have hs := (psi_convexOn 𝓕 P X hX).slope_mono_adjacent (x := kap P X q / 2) (y := kap P X q)
    (z := θ) (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith) hκθ
  rw [psi_kap 𝓕 P X hX hq] at hs
  have h1 : Shared.psi P X (kap P X q / 2) < q :=
    (psi_lt_iff 𝓕 P X hX hq (by linarith)).2 (by linarith)
  have h2 : 0 < (q - Shared.psi P X (kap P X q / 2)) / (kap P X q - kap P X q / 2) :=
    div_pos (by linarith) (by linarith)
  have h3 := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < θ - kap P X q)).mp
    (lt_of_lt_of_le h2 hs)
  linarith

theorem Phi_eq_kap {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : Shared.Phi (Shared.psi P X) q = kap P X q := by
  unfold Shared.Phi
  refine IsGreatest.csSup_eq ⟨⟨(kap_pos 𝓕 P X hX hq).le, psi_kap 𝓕 P X hX hq⟩, ?_⟩
  rintro θ ⟨-, hθq⟩
  by_contra h
  push Not at h
  exact (psi_gt_of_kap_lt 𝓕 P X hX hq h).ne' hθq

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

noncomputable def Ynr {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (p : ℝ × Ω) : ℝ :=
  -(sSup ((fun u => X u p.2) '' Set.Iic (Real.toNNReal p.1)) - X (Real.toNNReal p.1) p.2)

noncomputable abbrev nuq (q : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun s => ENNReal.ofReal (Real.exp (-(q * s))))

lemma nuq_finite {q : ℝ} (hq : 0 < q) : IsFiniteMeasure (nuq q) := by
  refine isFiniteMeasure_withDensity ?_
  have h := (exp_neg_integrableOn_Ioi 0 hq).lintegral_lt_top.ne
  simpa only [neg_mul] using h

lemma rexpP_eq_Ynr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {θ : ℝ} (hθ : 0 ≤ θ) (p : ℝ × Ω) :
    rexpP θ (Real.toNNReal p.1) (fun u => X u p.2) = ENNReal.ofReal (Real.exp (θ * Ynr X p)) := by
  rw [rexpP_eq_sup hθ _ _ (bddAbove_of_cadlag _ (hX.right_continuous p.2) (hX.left_limits p.2) _),
    Ynr, mul_neg]

lemma Ynr_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (p : ℝ × Ω) : Ynr X p ≤ 0 := by
  have hb := bddAbove_of_cadlag _ (hX.right_continuous p.2) (hX.left_limits p.2) (Real.toNNReal p.1)
  have : X (Real.toNNReal p.1) p.2 ≤ sSup ((fun u => X u p.2) '' Set.Iic (Real.toNNReal p.1)) :=
    le_csSup hb (Set.mem_image_of_mem _ (Set.mem_Iic.mpr le_rfl))
  unfold Ynr
  linarith

lemma measurable_Ynr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) : Measurable (Ynr X) := by
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hX.measurable u
  have heq : Ynr X = fun p => Real.log
      (rexpJ 1 (fun z : ℝ × Ω => Real.toNNReal z.1) (fun z u => X u z.2) p).toReal := by
    funext p
    rw [rexpJ_eq _ _ _ p (hX.right_continuous p.2), rexpP_eq_Ynr hX zero_le_one, one_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  rw [heq]
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (measurable_rexpJ 1 (measurable_real_toNNReal.comp measurable_fst) (hXp.comp measurable_snd)))

lemma rho_eq_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {θ : ℝ} (hθ : 0 ≤ θ) (q : ℝ) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (θ * Ynr X p)) ∂((nuq q).prod P) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) *
        ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P := by
  have hm : Measurable fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (θ * Ynr X p)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_Ynr hX)))
  rw [lintegral_prod _ hm.aemeasurable, nuq,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_expWeight q) hm.lintegral_prod_right']
  refine lintegral_congr fun s => ?_
  simp only [Pi.mul_apply]
  congr 1
  exact lintegral_congr fun ω => (rexpP_eq_Ynr hX hθ (s, ω)).symm

lemma integrable_exp_Ynr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun p => Real.exp (θ * Ynr X p)) ((nuq q).prod P) := by
  haveI := nuq_finite hq
  refine Integrable.of_bound ((Real.measurable_exp.comp
    (measurable_const.mul (measurable_Ynr hX))).aestronglyMeasurable) 1
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ (Ynr_nonpos hX p))

lemma rho_eq_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(q * s))) *
        ∫⁻ ω, rexpP θ (Real.toNNReal s) (fun u => X u ω) ∂P) =
      ENNReal.ofReal (mgf (Ynr X) ((nuq q).prod P) θ) := by
  rw [← rho_eq_prod P hX hθ q, mgf, ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_Ynr P hX hq hθ) (Eventually.of_forall fun p => (Real.exp_pos _).le)]

lemma Ioi_subset_interior_Ynr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {q : ℝ} (hq : 0 < q) :
    Set.Ioi (0 : ℝ) ⊆ interior (integrableExpSet (Ynr X) ((nuq q).prod P)) :=
  interior_maximal (fun θ hθ => integrable_exp_Ynr P hX hq (le_of_lt hθ)) isOpen_Ioi

lemma rho_closed_lt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθ : 0 ≤ θ) (hθκ : θ < kap P X q) :
    mgf (Ynr X) ((nuq q).prod P) θ * kap P X q * (q - Shared.psi P X θ) = kap P X q - θ := by
  obtain ⟨h, hψ⟩ := wh_closed 𝓕 P X hX hq hθ hθκ
  set κ := kap P X q
  set M := mgf (Ynr X) ((nuq q).prod P) θ
  have hM : 0 ≤ M := mgf_nonneg
  have hqψ : 0 < q - Shared.psi P X θ := by linarith
  have hκθ : 0 < κ - θ := by linarith
  have ha : 0 ≤ θ * (κ - θ)⁻¹ := mul_nonneg hθ (inv_nonneg.mpr hκθ.le)
  rw [rho_eq_mgf P hX.isSNLevy hq hθ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one ha,
    ← ENNReal.ofReal_mul hM, ENNReal.ofReal_eq_ofReal_iff (inv_nonneg.mpr hqψ.le)
      (mul_nonneg hM (by linarith))] at h
  have h2 : M * (1 + θ * (κ - θ)⁻¹) * (q - Shared.psi P X θ) = 1 := by
    rw [← h]; exact inv_mul_cancel₀ hqψ.ne'
  have hc : (κ - θ) * (κ - θ)⁻¹ = 1 := mul_inv_cancel₀ hκθ.ne'
  have key : (κ - θ) * (M * (1 + θ * (κ - θ)⁻¹) * (q - Shared.psi P X θ)) =
      M * κ * (q - Shared.psi P X θ) := by
    calc (κ - θ) * (M * (1 + θ * (κ - θ)⁻¹) * (q - Shared.psi P X θ))
        = M * (q - Shared.psi P X θ) * ((κ - θ) + θ * ((κ - θ) * (κ - θ)⁻¹)) := by ring
      _ = M * κ * (q - Shared.psi P X θ) := by rw [hc]; ring
  rw [h2, mul_one] at key
  exact key.symm

theorem rho_closed {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ) :
    mgf (Ynr X) ((nuq q).prod P) θ * kap P X q * (q - Shared.psi P X θ) = kap P X q - θ := by
  have hκ := kap_pos 𝓕 P X hX hq
  set F : ℝ → ℝ := fun θ => mgf (Ynr X) ((nuq q).prod P) θ * kap P X q * (q - Shared.psi P X θ) -
    (kap P X q - θ) with hFdef
  have hA : AnalyticOnNhd ℝ F (Set.Ioi 0) := by
    have h1 : AnalyticOnNhd ℝ (mgf (Ynr X) ((nuq q).prod P)) (Set.Ioi 0) :=
      analyticOnNhd_mgf.mono (Ioi_subset_interior_Ynr P hX.isSNLevy hq)
    exact ((h1.mul analyticOnNhd_const).mul
      (analyticOnNhd_const.sub (psi_analytic 𝓕 P X hX))).sub
      (analyticOnNhd_const.sub analyticOnNhd_id)
  have hev : F =ᶠ[𝓝 (kap P X q / 2)] 0 := by
    refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : (0 : ℝ) < kap P X q / 2)
      (by linarith : kap P X q / 2 < kap P X q)) fun x hx => ?_
    simp only [Set.mem_setOf_eq, Pi.zero_apply, hFdef]
    rw [rho_closed_lt 𝓕 P X hX hq hx.1.le hx.2, sub_self]
  have hz := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ioi 0).isPreconnected
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < kap P X q / 2)) hev (Set.mem_Ioi.mpr hθ)
  simp only [Pi.zero_apply, hFdef] at hz
  linarith

theorem rho_gt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθκ : kap P X q < θ) :
    mgf (Ynr X) ((nuq q).prod P) θ =
      (θ - kap P X q) / (kap P X q * (Shared.psi P X θ - q)) := by
  have hκ := kap_pos 𝓕 P X hX hq
  have hψ := psi_gt_of_kap_lt 𝓕 P X hX hq hθκ
  have h := rho_closed 𝓕 P X hX hq (lt_trans hκ hθκ)
  have hd : kap P X q * (Shared.psi P X θ - q) ≠ 0 := (mul_pos hκ (by linarith)).ne'
  rw [eq_div_iff hd]
  linear_combination -h

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

noncomputable def Gq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (q x : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ p, (if -Ynr X p ≤ x then ENNReal.ofReal (Real.exp (kap P X q * Ynr X p)) else 0)
    ∂((nuq q).prod P)

noncomputable def Wq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (q x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else kap P X q * Real.exp (kap P X q * x) * (Gq P X q x).toReal

lemma measurable_Gq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) (q : ℝ) : Measurable (Gq P X q) := by
  have hY := measurable_Ynr hX
  have hm : Measurable fun z : ℝ × (ℝ × Ω) =>
      if -Ynr X z.2 ≤ z.1 then ENNReal.ofReal (Real.exp (kap P X q * Ynr X z.2)) else 0 :=
    Measurable.ite (measurableSet_le (hY.comp measurable_snd).neg measurable_fst)
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (hY.comp measurable_snd)))) measurable_const
  exact hm.lintegral_prod_right'

lemma Gq_ne_top {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) (x : ℝ) : Gq P X q x ≠ ⊤ := by
  haveI := nuq_finite hq
  have hκ := kap_pos 𝓕 P X hX hq
  refine ne_top_of_le_ne_top (measure_ne_top ((nuq q).prod P) Set.univ) ?_
  rw [← lintegral_one]
  refine lintegral_mono fun p => ?_
  split_ifs
  · exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hκ.le (Ynr_nonpos hX.isSNLevy p)))
  · exact bot_le

lemma Wq_nonneg {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) (x : ℝ) : 0 ≤ Wq P X q x := by
  have hκ := kap_pos 𝓕 P X hX hq
  unfold Wq
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg hκ.le (Real.exp_pos _).le) ENNReal.toReal_nonneg

lemma measurable_Wq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) (q : ℝ) : Measurable (Wq P X q) :=
  Measurable.ite measurableSet_Iic measurable_const
    ((measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
      (ENNReal.measurable_toReal.comp (measurable_Gq P hX q)))

lemma lintegral_exp_Ioi_c {a : ℝ} (ha : a < 0) (r : ℝ) :
    ∫⁻ x in Set.Ioi r, ENNReal.ofReal (Real.exp (a * x)) = ENNReal.ofReal (-Real.exp (a * r) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha r)
    (Eventually.of_forall fun x => (Real.exp_pos _).le), integral_exp_mul_Ioi ha r]

lemma level_tail {κ θ r : ℝ} (hκ : 0 < κ) (hθ : κ < θ) (hr : 0 ≤ r) :
    ∫⁻ x in Set.Ioi (0 : ℝ), (if r ≤ x then ENNReal.ofReal (κ * Real.exp ((κ - θ) * x)) else 0) =
      ENNReal.ofReal (κ * (Real.exp ((κ - θ) * r) / (θ - κ))) := by
  have h1 : ∀ x : ℝ, (if r ≤ x then ENNReal.ofReal (κ * Real.exp ((κ - θ) * x)) else 0) =
      (Set.Ici r).indicator (fun x => ENNReal.ofReal (κ * Real.exp ((κ - θ) * x))) x := by
    intro x
    simp only [Set.indicator_apply, Set.mem_Ici]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hset : (Set.Ici r ∩ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.Ioi r := by
    rcases eq_or_lt_of_le hr with h | h
    · have : (Set.Ici r ∩ Set.Ioi 0 : Set ℝ) = Set.Ioi r := by
        rw [← h]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
        exact ⟨fun h => h.2, fun hx => ⟨hx.le, hx⟩⟩
      rw [this]
      exact EventuallyEq.rfl
    · have : (Set.Ici r ∩ Set.Ioi 0 : Set ℝ) = Set.Ici r := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
        exact ⟨fun h => h.1, fun hx => ⟨hx, lt_of_lt_of_le h hx⟩⟩
      rw [this]
      exact Ioi_ae_eq_Ici.symm
  rw [setLIntegral_congr hset]
  simp_rw [ENNReal.ofReal_mul hκ.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exp_Ioi_c (by linarith : κ - θ < 0) r]
  congr 2
  rw [neg_div, ← div_neg, neg_sub]

theorem lintegral_laplace_Wq {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθ : kap P X q < θ) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * x) * Wq P X q x) =
      ENNReal.ofReal (Shared.psi P X θ - q)⁻¹ := by
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  have hκ := kap_pos 𝓕 P X hX hq
  set κ := kap P X q with hκdef
  have hY := measurable_Ynr hXL

  have hstep1 : ∀ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * x) * Wq P X q x) =
      ∫⁻ p, (if -Ynr X p ≤ x then ENNReal.ofReal (κ * Real.exp ((κ - θ) * x)) *
        ENNReal.ofReal (Real.exp (κ * Ynr X p)) else 0) ∂((nuq q).prod P) := by
    intro x hx
    have hG := Gq_ne_top 𝓕 P X hX hq x
    unfold Wq
    rw [if_neg (not_le.mpr hx)]
    have he : Real.exp (-θ * x) * (κ * Real.exp (κ * x) * (Gq P X q x).toReal) =
        (κ * Real.exp ((κ - θ) * x)) * (Gq P X q x).toReal := by
      rw [show (κ - θ) * x = κ * x + -θ * x by ring, Real.exp_add]; ring
    rw [he, ENNReal.ofReal_mul (mul_nonneg hκ.le (Real.exp_pos _).le), ENNReal.ofReal_toReal hG,
      Gq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    split_ifs <;> first | rfl | simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep1]

  have hmH : Measurable fun z : ℝ × (ℝ × Ω) =>
      if -Ynr X z.2 ≤ z.1 then ENNReal.ofReal (κ * Real.exp ((κ - θ) * z.1)) *
        ENNReal.ofReal (Real.exp (κ * Ynr X z.2)) else 0 :=
    Measurable.ite (measurableSet_le (hY.comp measurable_snd).neg measurable_fst)
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_fst)))).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (hY.comp measurable_snd))))) measurable_const
  rw [lintegral_lintegral_swap hmH.aemeasurable]

  have hstep3 : ∀ p : ℝ × Ω, ∫⁻ x in Set.Ioi (0 : ℝ), (if -Ynr X p ≤ x then
      ENNReal.ofReal (κ * Real.exp ((κ - θ) * x)) * ENNReal.ofReal (Real.exp (κ * Ynr X p))
      else 0) = ENNReal.ofReal (κ / (θ - κ)) * ENNReal.ofReal (Real.exp (θ * Ynr X p)) := by
    intro p
    have hr : 0 ≤ -Ynr X p := neg_nonneg.mpr (Ynr_nonpos hXL p)
    have h1 : ∀ x : ℝ, (if -Ynr X p ≤ x then
        ENNReal.ofReal (κ * Real.exp ((κ - θ) * x)) * ENNReal.ofReal (Real.exp (κ * Ynr X p))
        else 0) = ENNReal.ofReal (Real.exp (κ * Ynr X p)) *
          (if -Ynr X p ≤ x then ENNReal.ofReal (κ * Real.exp ((κ - θ) * x)) else 0) := by
      intro x
      split_ifs <;> simp [mul_comm]
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, level_tail hκ hθ hr,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (div_nonneg hκ.le (by linarith))]
    congr 1
    have hexp : Real.exp (κ * Ynr X p) * Real.exp ((κ - θ) * -Ynr X p) = Real.exp (θ * Ynr X p) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (κ * Ynr X p) * (κ * (Real.exp ((κ - θ) * -Ynr X p) / (θ - κ)))
        = κ / (θ - κ) * (Real.exp (κ * Ynr X p) * Real.exp ((κ - θ) * -Ynr X p)) := by ring
      _ = κ / (θ - κ) * Real.exp (θ * Ynr X p) := by rw [hexp]
  simp_rw [hstep3]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, rho_eq_prod P hXL (by linarith) q,
    rho_eq_mgf P hXL hq (by linarith), rho_gt 𝓕 P X hX hq hθ,
    ← ENNReal.ofReal_mul (div_nonneg hκ.le (by linarith))]
  congr 1
  have hψ := psi_gt_of_kap_lt 𝓕 P X hX hq hθ
  have h1 : θ - κ ≠ 0 := by linarith
  have h2 : Shared.psi P X θ - q ≠ 0 := by linarith
  rw [← hκdef]
  field_simp

theorem laplace_Wq {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {θ : ℝ} (hθ : kap P X q < θ) :
    IntegrableOn (fun x => Real.exp (-θ * x) * Wq P X q x) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi 0, Real.exp (-θ * x) * Wq P X q x = (Shared.psi P X θ - q)⁻¹ := by
  have hψ := psi_gt_of_kap_lt 𝓕 P X hX hq hθ
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun x => Real.exp (-θ * x) * Wq P X q x :=
    Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (Wq_nonneg 𝓕 P X hX hq x)
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-θ * x) * Wq P X q x)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (measurable_Wq P hX.isSNLevy q)).aestronglyMeasurable
  have hL := lintegral_laplace_Wq 𝓕 P X hX hq hθ
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hL]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hL,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith))]

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

open Filter Topology

theorem Wq_continuousOn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q)
    (hat : ∀ x : ℝ, 0 < x → ((nuq q).prod P) {p | -Ynr X p = x} = 0) :
    ContinuousOn (Wq P X q) (Set.Ioi 0) := by
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  have hκ := kap_pos 𝓕 P X hX hq
  have hY := measurable_Ynr hXL
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  apply ContinuousAt.continuousWithinAt
  have hGc : ContinuousAt (Gq P X q) x := by
    unfold ContinuousAt Gq
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun y => Measurable.ite (measurableSet_le hY.neg measurable_const)
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hY)))
        measurable_const)
      (Eventually.of_forall fun y => Eventually.of_forall fun p => ?_)
      (by rw [lintegral_one]; exact measure_ne_top _ _) ?_
    · split_ifs
      · exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hκ.le (Ynr_nonpos hXL p)))
      · exact bot_le
    · have hae : ∀ᵐ p ∂((nuq q).prod P), -Ynr X p ≠ x :=
        ae_iff.2 (by simpa only [ne_eq, not_not] using hat x hx0)
      filter_upwards [hae] with p hp
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · refine tendsto_const_nhds.congr' ((eventually_gt_nhds hlt).mono fun y hy => ?_)
        exact (if_pos hlt.le).trans (if_pos hy.le).symm
      · refine tendsto_const_nhds.congr' ((eventually_lt_nhds hgt).mono fun y hy => ?_)
        exact (if_neg (not_le.mpr hgt)).trans (if_neg (not_le.mpr hy)).symm
  have hW : ∀ᶠ y in 𝓝 x, kap P X q * Real.exp (kap P X q * y) * (Gq P X q y).toReal =
      Wq P X q y :=
    (eventually_gt_nhds hx0).mono fun y hy => by
      unfold Wq
      rw [if_neg (not_le.mpr hy)]
  have hc : ContinuousAt (fun y => kap P X q * Real.exp (kap P X q * y) * (Gq P X q y).toReal) x :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.mul
      ((ENNReal.continuousAt_toReal (Gq_ne_top 𝓕 P X hX hq x)).comp hGc)
  exact hc.congr hW

lemma tilt_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) : Shared.tilt P X 0 = Shared.psi P X := by
  funext θ
  simp [Shared.tilt, Shared.psi]

theorem isScaleFun_Wq {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q)
    (hat : ∀ x : ℝ, 0 < x → ((nuq q).prod P) {p | -Ynr X p = x} = 0) :
    Shared.IsScaleFun (Shared.tilt P X 0) q (Wq P X q) := by
  rw [tilt_zero]
  refine ⟨Wq_nonneg 𝓕 P X hX hq, fun x hx => ?_, Wq_continuousOn 𝓕 P X hX hq hat, fun θ hθ => ?_⟩
  · unfold Wq
    rw [if_pos hx]
  · rw [Phi_eq_kap 𝓕 P X hX hq] at hθ
    exact laplace_Wq 𝓕 P X hX hq hθ

end Avram2004.Markov92562e40
namespace Avram2004.Markov92562e40

open Filter Topology Complex

theorem ext_of_laplace {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h₁ : ν₁ (Set.Ioi 0) = 0) (h₂ : ν₂ (Set.Ioi 0) = 0)
    (h : ∀ θ : ℝ, 0 < θ → ∫ y, Real.exp (θ * y) ∂ν₁ = ∫ y, Real.exp (θ * y) ∂ν₂) :
    ν₁ = ν₂ := by
  have hae : ∀ {ν : Measure ℝ}, ν (Set.Ioi 0) = 0 → ∀ᵐ y ∂ν, y ≤ 0 := fun hν =>
    ae_iff.2 (by
      rw [show {a : ℝ | ¬ a ≤ 0} = Set.Ioi 0 from by ext; simp]
      exact hν)
  have hint : ∀ {ν : Measure ℝ} [IsFiniteMeasure ν], ν (Set.Ioi 0) = 0 →
      Set.Ioi (0 : ℝ) ⊆ interior (integrableExpSet id ν) := by
    intro ν _ hν
    refine interior_maximal (fun θ hθ => ?_) isOpen_Ioi
    refine Integrable.of_bound ((Real.measurable_exp.comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable) 1 ?_
    filter_upwards [hae hν] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hθ) hy)
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hA : ∀ {ν : Measure ℝ} [IsFiniteMeasure ν], ν (Set.Ioi 0) = 0 →
      AnalyticOnNhd ℂ (complexMGF id ν) U := by
    intro ν _ hν
    exact analyticOnNhd_complexMGF.mono fun z hz => hint hν hz
  have hUc : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage reLm).isPreconnected
  have h1U : (1 : ℂ) ∈ U := by simp [hU]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), complexMGF id ν₁ z = complexMGF id ν₂ z := by
    rw [frequently_iff_seq_forall]
    refine ⟨fun n : ℕ => ((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ), ?_, fun n => ?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 (1 + 0)) := by
          refine tendsto_const_nhds.add ?_
          have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
            tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
          refine (h2.inv_tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
          simp only [Pi.inv_apply, one_div]
        rw [add_zero] at this
        have := (continuous_ofReal.tendsto 1).comp this
        simpa only [Function.comp_def, Complex.ofReal_one] using this
      · refine Eventually.of_forall fun n => ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        have h3 : (1 + 1 / ((n : ℝ) + 2) : ℝ) = 1 := by exact_mod_cast heq
        have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    · have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 2) := by positivity
      rw [complexMGF_ofReal, complexMGF_ofReal]
      congr 1
      simpa only [mgf, id] using h _ hpos
  have hEq : Set.EqOn (complexMGF id ν₁) (complexMGF id ν₂) U :=
    (hA h₁).eqOn_of_preconnected_of_frequently_eq (hA h₂) hUc h1U hfreq
  have hlim : ∀ {ν : Measure ℝ} [IsFiniteMeasure ν], ν (Set.Ioi 0) = 0 → ∀ t : ℝ,
      Tendsto (fun ε : ℝ => complexMGF id ν ((ε : ℂ) + t * I)) (𝓝[>] 0)
        (𝓝 (∫ y, cexp (t * y * I) ∂ν)) := by
    intro ν _ hν t
    simp only [complexMGF, id]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun ε => (by fun_prop : Continuous fun y : ℝ =>
        cexp (((ε : ℂ) + t * I) * y)).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [hae hν] with y hy
      rw [Complex.norm_exp]
      have : (((ε : ℂ) + t * I) * (y : ℂ)).re = ε * y := by simp
      rw [this]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε) hy)
    · refine Eventually.of_forall fun y => ?_
      have hc : Continuous fun ε : ℝ => cexp (((ε : ℂ) + t * I) * y) := by fun_prop
      have h0 : cexp ((((0 : ℝ) : ℂ) + t * I) * y) = cexp (t * y * I) := by
        congr 1
        push_cast
        ring
      rw [← h0]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_apply_real]
  refine tendsto_nhds_unique ((hlim h₁ t).congr' ?_) (hlim h₂ t)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hEq (show (0 : ℝ) < ((ε : ℂ) + t * I).re by simpa using hε)

end Avram2004.Markov92562e40
namespace Avram2004.Markov92562e40

open Filter Topology

def Ex {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (x : ℝ) : Set (ℝ × Ω) :=
  {p | ∃ u, u < Real.toNNReal p.1 ∧ x < X u p.2}

lemma measurableSet_Ex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (x : ℝ) : MeasurableSet (Ex X x) := by
  have : Ex X x = ⋃ r : ℚ, {p : ℝ × Ω | Real.toNNReal r < Real.toNNReal p.1} ∩
      {p : ℝ × Ω | x < X (Real.toNNReal r) p.2} := by
    ext p
    simp only [Ex, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact exists_rat_hit (fun u => X u p.2) (hX.right_continuous p.2) h
    · rintro ⟨r, h1, h2⟩
      exact ⟨_, h1, h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun r => (measurableSet_lt measurable_const
    (measurable_real_toNNReal.comp measurable_fst)).inter
    (measurableSet_lt measurable_const ((hX.measurable _).comp measurable_snd))

lemma laplace_exp {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 ≤ q) {x : ℝ} (hx : 0 < x) :
    ∫⁻ ω in {ω | ∃ u, x < X u ω}, expPass X q x ω ∂P =
      ENNReal.ofReal (Real.exp (-(kap P X q * x))) := by
  rw [laplace_rpow 𝓕 P X hX hq hx, laplace_eq_kap 𝓕 P X hX hq,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hx.le, ← Real.exp_mul, neg_mul]

lemma lintegral_Ex {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 ≤ q) {x : ℝ} (hx : 0 < x) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ p in Ex X x, ENNReal.ofReal (Real.exp (θ * Ynr X p)) ∂((nuq q).prod P) =
      ENNReal.ofReal (Real.exp (-(kap P X q * x))) *
        ∫⁻ p, ENNReal.ofReal (Real.exp (θ * Ynr X p)) ∂((nuq q).prod P) := by
  have hXL := hX.isSNLevy
  have hE := measurableSet_Ex hXL x
  have hm : Measurable fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (θ * Ynr X p)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_Ynr hXL)))
  rw [rho_eq_prod P hXL hθ q, ← laplace_exp 𝓕 P X hX hq hx, ← wh_resolvent 𝓕 P X hX hx.le hθ q,
    ← lintegral_indicator hE, lintegral_prod _ (hm.indicator hE).aemeasurable, nuq,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_expWeight q)
      (hm.indicator hE).lintegral_prod_right']
  refine lintegral_congr fun s => ?_
  simp only [Pi.mul_apply]
  congr 1
  have hs : MeasurableSet {ω | ∃ u, u < Real.toNNReal s ∧ x < X u ω} :=
    measurable_prodMk_left hE
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun ω => ?_
  by_cases h : ∃ u, u < Real.toNNReal s ∧ x < X u ω
  · rw [Set.indicator_of_mem (show (s, ω) ∈ Ex X x from h),
      Set.indicator_of_mem (show ω ∈ {ω | ∃ u, u < Real.toNNReal s ∧ x < X u ω} from h)]
    exact (rexpP_eq_Ynr hXL hθ (s, ω)).symm
  · rw [Set.indicator_of_notMem (show (s, ω) ∉ Ex X x from h),
      Set.indicator_of_notMem (show ω ∉ {ω | ∃ u, u < Real.toNNReal s ∧ x < X u ω} from h)]

theorem law_Ex {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x) {B : Set ℝ} (hB : MeasurableSet B) :
    ((nuq q).prod P) (Ex X x ∩ Ynr X ⁻¹' B) =
      ENNReal.ofReal (Real.exp (-(kap P X q * x))) * ((nuq q).prod P) (Ynr X ⁻¹' B) := by
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  have hY := measurable_Ynr hXL
  have hE := measurableSet_Ex hXL x
  set c := ENNReal.ofReal (Real.exp (-(kap P X q * x))) with hc
  set μ := (nuq q).prod P with hμ
  have hpre : Ynr X ⁻¹' Set.Ioi 0 = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
    exact Ynr_nonpos hXL p
  haveI : IsFiniteMeasure (c • μ.map (Ynr X)) :=
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hexp : ∀ θ : ℝ, Measurable fun y : ℝ => Real.exp (θ * y) := fun θ =>
    Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have key : (μ.restrict (Ex X x)).map (Ynr X) = c • μ.map (Ynr X) := by
    apply ext_of_laplace
    · rw [Measure.map_apply hY measurableSet_Ioi, hpre, measure_empty]
    · rw [Measure.smul_apply, Measure.map_apply hY measurableSet_Ioi, hpre, measure_empty,
        smul_zero]
    · intro θ hθ
      rw [integral_map hY.aemeasurable (hexp θ).aestronglyMeasurable, integral_smul_measure,
        integral_map hY.aemeasurable (hexp θ).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => (Real.exp_pos _).le)
          ((hexp θ).comp hY).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => (Real.exp_pos _).le)
          ((hexp θ).comp hY).aestronglyMeasurable]
      rw [lintegral_Ex 𝓕 P X hX hq.le hx hθ.le, ENNReal.toReal_mul, hc,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have h : ((μ.restrict (Ex X x)).map (Ynr X)) B = (c • μ.map (Ynr X)) B := by rw [key]
  rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), Measure.smul_apply,
    Measure.map_apply hY hB, smul_eq_mul] at h
  rw [Set.inter_comm]
  exact h

lemma block_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {A B Y : Set α} (hB : MeasurableSet B) (hBA : B ⊆ A) {a b κ : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hκ : 0 ≤ κ)
    (hAY : μ (A ∩ Y) = ENNReal.ofReal (Real.exp (-(κ * a))) * μ Y)
    (hBY : μ (B ∩ Y) = ENNReal.ofReal (Real.exp (-(κ * b))) * μ Y) :
    μ ((A \ B) ∩ Y) ≤ ENNReal.ofReal (κ * (b - a)) * μ Y := by
  have hsplit : μ (B ∩ Y) + μ ((A \ B) ∩ Y) = μ (A ∩ Y) := by
    have h1 : (A ∩ Y) ∩ B = B ∩ Y := by
      ext z
      simp only [Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hBA h.1, h.2⟩, h.1⟩⟩
    have h2 : (A ∩ Y) \ B = (A \ B) ∩ Y := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_diff]
      tauto
    rw [← h1, ← h2]
    exact measure_inter_add_diff _ hB
  have hreal : Real.exp (-(κ * a)) ≤ Real.exp (-(κ * b)) + κ * (b - a) := by
    have h1 := Real.add_one_le_exp (-(κ * (b - a)))
    have h2 : Real.exp (-(κ * b)) = Real.exp (-(κ * a)) * Real.exp (-(κ * (b - a))) := by
      rw [← Real.exp_add]
      ring_nf
    have hE0 := (Real.exp_pos (-(κ * a))).le
    have hE1 : Real.exp (-(κ * a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ ha))
    have hd : 0 ≤ κ * (b - a) := mul_nonneg hκ (sub_nonneg.mpr hab)
    have h3 : Real.exp (-(κ * a)) * (1 - Real.exp (-(κ * (b - a)))) ≤
        Real.exp (-(κ * a)) * (κ * (b - a)) :=
      mul_le_mul_of_nonneg_left (by linarith) hE0
    have h4 : Real.exp (-(κ * a)) * (κ * (b - a)) ≤ κ * (b - a) :=
      mul_le_of_le_one_left hd hE1
    rw [h2]
    nlinarith
  have hne : μ (B ∩ Y) ≠ ⊤ := measure_ne_top _ _
  refine (ENNReal.add_le_add_iff_left hne).1 ?_
  rw [hsplit, hAY, hBY, ← add_mul, ← ENNReal.ofReal_add (Real.exp_pos _).le
    (mul_nonneg hκ (sub_nonneg.mpr hab))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) _

theorem resolvent_atom_zero {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) :
    ((nuq q).prod P) {p | X (Real.toNNReal p.1) p.2 = 0} = 0 := by
  have hXL := hX.isSNLevy
  haveI := nuq_finite hq
  have hY := measurable_Ynr hXL
  have hκ := kap_pos 𝓕 P X hX hq
  set κ := kap P X q with hκdef
  set μ := (nuq q).prod P with hμ
  set Z := {p : ℝ × Ω | X (Real.toNNReal p.1) p.2 = 0} with hZ

  have hb : ∀ p : ℝ × Ω, BddAbove ((fun u => X u p.2) '' Set.Iic (Real.toNNReal p.1)) := fun p =>
    bddAbove_of_cadlag _ (hXL.right_continuous p.2) (hXL.left_limits p.2) _
  have hYZ : ∀ p ∈ Z, Ynr X p = -sSup ((fun u => X u p.2) '' Set.Iic (Real.toNNReal p.1)) := by
    intro p hp
    simp only [hZ, Set.mem_setOf_eq] at hp
    simp only [Ynr, hp, sub_zero]
  have F1 : ∀ p ∈ Z, ∀ c : ℝ, -c ≤ Ynr X p → p ∉ Ex X c := by
    intro p hp c hc ⟨u, hu, hxu⟩
    have h1 : X u p.2 ≤ sSup ((fun u => X u p.2) '' Set.Iic (Real.toNNReal p.1)) :=
      le_csSup (hb p) (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hu.le))
    rw [hYZ p hp] at hc
    linarith
  have F2 : ∀ p ∈ Z, ∀ c : ℝ, 0 ≤ c → Ynr X p < -c → p ∈ Ex X c := by
    intro p hp c hc0 hc
    rw [hYZ p hp] at hc
    have hlt : c < sSup ((fun u => X u p.2) '' Set.Iic (Real.toNNReal p.1)) := by linarith
    obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
      (Set.image_nonempty.mpr ⟨_, Set.mem_Iic.mpr le_rfl⟩) hlt
    refine ⟨u, lt_of_le_of_ne (Set.mem_Iic.mp hu) fun heq => ?_, hy⟩
    have : X (Real.toNNReal p.1) p.2 = 0 := hp
    rw [heq] at hy
    linarith

  have hbound : ∀ ε : ℝ, 0 < ε →
      μ Z ≤ ENNReal.ofReal (κ * ε) * μ Set.univ + ENNReal.ofReal (κ * ε) * μ Set.univ := by
    intro ε hε
    set E' : ℕ → Set (ℝ × Ω) := fun k => if k = 0 then Set.univ else Ex X (k * ε) with hE'
    have hE'm : ∀ k, MeasurableSet (E' k) := by
      intro k
      by_cases hk : k = 0
      · simp only [hE', hk, if_true]
        exact MeasurableSet.univ
      · simp only [hE', hk, if_false]
        exact measurableSet_Ex hXL _
    have hE'law : ∀ k : ℕ, ∀ B : Set ℝ, MeasurableSet B →
        μ (E' k ∩ Ynr X ⁻¹' B) = ENNReal.ofReal (Real.exp (-(κ * (k * ε)))) * μ (Ynr X ⁻¹' B) := by
      intro k B hB
      by_cases hk : k = 0
      · simp [hE', hk]
      · simp only [hE', hk, if_false]
        exact law_Ex 𝓕 P X hX hq (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hε) hB
    have hsucc : ∀ k : ℕ, E' (k + 1) = Ex X ((k + 1 : ℕ) * ε) := fun k => by
      simp only [hE', Nat.succ_ne_zero, if_false]
    set Yk : ℕ → Set (ℝ × Ω) := fun k => Ynr X ⁻¹' Set.Ico (-(((k : ℝ) + 1) * ε)) (-((k : ℝ) * ε))
      with hYk
    have hcover : Z ⊆ ((Set.univ \ Ex X ε) ∩ Ynr X ⁻¹' {0}) ∪
        ⋃ k : ℕ, (E' k \ E' (k + 1)) ∩ Yk k := by
      intro p hp
      rcases eq_or_lt_of_le (Ynr_nonpos hXL p) with h0 | hneg
      · left
        refine ⟨⟨Set.mem_univ _, F1 p hp ε (by rw [h0]; linarith)⟩, ?_⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact h0
      · right
        set S := -Ynr X p with hS
        have hSpos : 0 < S / ε := div_pos (by linarith) hε
        set n := ⌈S / ε⌉₊ with hn
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hSpos).ne'
        have hle : S / ε ≤ n := Nat.le_ceil _
        have hlt : (n : ℝ) < S / ε + 1 := Nat.ceil_lt_add_one hSpos.le
        have hk : ((n - 1 : ℕ) : ℝ) = n - 1 := by
          rw [Nat.cast_sub hn1, Nat.cast_one]
        refine Set.mem_iUnion.mpr ⟨n - 1, ⟨?_, ?_⟩, ?_⟩
        · by_cases hk0 : n - 1 = 0
          · simp only [hE', hk0, if_true]
            exact Set.mem_univ _
          · simp only [hE', hk0, if_false]
            refine F2 p hp _ (mul_nonneg (Nat.cast_nonneg _) hε.le) ?_
            rw [hk]
            have : ((n : ℝ) - 1) * ε < S := by
              have := (lt_div_iff₀ hε).1 (show (n : ℝ) - 1 < S / ε by linarith)
              linarith
            linarith
        · rw [hsucc]
          refine F1 p hp _ ?_
          have hn' : ((n - 1 + 1 : ℕ) : ℝ) = n := by
            rw [Nat.sub_add_cancel hn1]
          rw [hn']
          have : S ≤ n * ε := (div_le_iff₀ hε).1 hle
          linarith
        · simp only [hYk, Set.mem_preimage, Set.mem_Ico]
          rw [hk]
          have h1 : S ≤ n * ε := (div_le_iff₀ hε).1 hle
          have h2 : ((n : ℝ) - 1) * ε < S := by
            have := (lt_div_iff₀ hε).1 (show (n : ℝ) - 1 < S / ε by linarith)
            linarith
          constructor <;> nlinarith
    have hYkm : ∀ k, MeasurableSet (Yk k) := fun k => hY measurableSet_Ico
    have hdisj : Pairwise (Function.onFun Disjoint Yk) := by
      intro i j hij
      refine Disjoint.preimage _ ?_
      rw [Set.Ico_disjoint_Ico]
      rcases lt_or_gt_of_ne hij with h | h
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        have : -((j : ℝ) * ε) ≤ -(((i : ℝ) + 1) * ε) := by nlinarith
        exact (min_le_right _ _).trans (this.trans (le_max_left _ _))
      · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        have : -((i : ℝ) * ε) ≤ -(((j : ℝ) + 1) * ε) := by nlinarith
        exact (min_le_left _ _).trans (this.trans (le_max_right _ _))
    have hblk : ∀ k : ℕ, μ ((E' k \ E' (k + 1)) ∩ Yk k) ≤ ENNReal.ofReal (κ * ε) * μ (Yk k) := by
      intro k
      have h := block_bound μ (hE'm (k + 1)) ?_ (mul_nonneg (Nat.cast_nonneg k) hε.le)
        (show (k : ℝ) * ε ≤ ((k + 1 : ℕ) : ℝ) * ε by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hε.le) hκ.le
        (hE'law k (Set.Ico (-(((k : ℝ) + 1) * ε)) (-((k : ℝ) * ε))) measurableSet_Ico)
        (hE'law (k + 1) (Set.Ico (-(((k : ℝ) + 1) * ε)) (-((k : ℝ) * ε))) measurableSet_Ico)
      · have : ((k + 1 : ℕ) : ℝ) * ε - (k : ℝ) * ε = ε := by push_cast; ring
        rw [this] at h
        exact h
      · intro z hz
        by_cases hk : k = 0
        · simp only [hE', hk, if_true]
          exact Set.mem_univ _
        · rw [hsucc] at hz
          simp only [hE', hk, if_false]
          obtain ⟨u, hu, hxu⟩ := hz
          refine ⟨u, hu, lt_of_le_of_lt ?_ hxu⟩
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hε.le
    have hfirst : μ ((Set.univ \ Ex X ε) ∩ Ynr X ⁻¹' {0}) ≤
        ENNReal.ofReal (κ * ε) * μ Set.univ := by
      have h := block_bound μ (measurableSet_Ex hXL ε) (Set.subset_univ _) le_rfl hε.le hκ.le
        (show μ (Set.univ ∩ Ynr X ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-(κ * 0))) *
            μ (Ynr X ⁻¹' {0}) by simp)
        (law_Ex 𝓕 P X hX hq hε (measurableSet_singleton 0))
      rw [sub_zero] at h
      exact h.trans (mul_le_mul_right (measure_mono (Set.subset_univ _)) _)
    calc μ Z ≤ μ (((Set.univ \ Ex X ε) ∩ Ynr X ⁻¹' {0}) ∪
          ⋃ k : ℕ, (E' k \ E' (k + 1)) ∩ Yk k) := measure_mono hcover
      _ ≤ μ ((Set.univ \ Ex X ε) ∩ Ynr X ⁻¹' {0}) +
          ∑' k : ℕ, μ ((E' k \ E' (k + 1)) ∩ Yk k) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
      _ ≤ ENNReal.ofReal (κ * ε) * μ Set.univ + ∑' k : ℕ, ENNReal.ofReal (κ * ε) * μ (Yk k) :=
          add_le_add hfirst (ENNReal.tsum_le_tsum hblk)
      _ ≤ ENNReal.ofReal (κ * ε) * μ Set.univ + ENNReal.ofReal (κ * ε) * μ Set.univ := by
          refine add_le_add le_rfl ?_
          rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj hYkm]
          exact mul_le_mul_right (measure_mono (Set.subset_univ _)) _

  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (κ * (1 / ((n : ℝ) + 1))) * μ Set.univ +
      ENNReal.ofReal (κ * (1 / ((n : ℝ) + 1))) * μ Set.univ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (κ * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        ((tendsto_const_nhds (x := κ)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa only [mul_zero, ENNReal.ofReal_zero] using this
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr (measure_ne_top μ Set.univ))
    rw [zero_mul] at h2
    simpa only [add_zero] using h2.add h2
  exact le_antisymm (ge_of_tendsto' htend fun n => hbound (1 / ((n : ℝ) + 1)) (by positivity))
    bot_le

end Avram2004.Markov92562e40
namespace Avram2004.Markov92562e40

open Filter Topology

lemma measurable_Ynr_past {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) (s : ℝ) :
    Measurable[𝓕 (Real.toNNReal s)] (fun ω => Ynr X (s, ω)) := by
  have hXL := hX.isSNLevy
  have heq : (fun ω => Ynr X (s, ω)) =
      fun ω => Real.log (rexpQ 1 (Real.toNNReal s) (fun u => X u ω)).toReal := by
    funext ω
    rw [← rexpP_eq_rexpQ 1 _ _ (hXL.right_continuous ω), rexpP_eq_Ynr hXL zero_le_one (s, ω),
      one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  rw [heq]
  have hm : ∀ u, u ≤ Real.toNNReal s → Measurable[𝓕 (Real.toNNReal s)] (X u) := fun u hu =>
    (hX.adapted u).mono (𝓕.mono hu) le_rfl
  refine Real.measurable_log.comp (ENNReal.measurable_toReal.comp ?_)
  unfold rexpQ
  refine Measurable.min measurable_const (Measurable.iInf fun r => ?_)
  unfold rterm
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((((hm _ r.2).sub (hm _ le_rfl)).const_mul 1).neg))

lemma reflect_step (f : ℝ≥0 → ℝ) (hb : ∀ t, BddAbove (f '' Set.Iic t)) {s h : ℝ≥0} {y : ℝ}
    (hs : sSup (f '' Set.Iic s) - f s = y) (hlt : ∀ u, u ≤ h → f (s + u) - f s < y) :
    sSup (f '' Set.Iic (s + h)) - f (s + h) = y - (f (s + h) - f s) := by
  suffices hS : sSup (f '' Set.Iic (s + h)) = sSup (f '' Set.Iic s) by
    rw [hS]
    linarith
  apply le_antisymm
  · refine csSup_le (Set.image_nonempty.mpr ⟨s + h, Set.mem_Iic.mpr le_rfl⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases hus : u ≤ s
    · exact le_csSup (hb s) ⟨u, Set.mem_Iic.mpr hus, rfl⟩
    · push Not at hus
      have hu1 : u = s + (u - s) := (add_tsub_cancel_of_le hus.le).symm
      have hu2 : u - s ≤ h := tsub_le_iff_left.mpr (Set.mem_Iic.mp hu)
      have h3 := hlt (u - s) hu2
      rw [← hu1] at h3
      linarith
  · exact csSup_le_csSup (hb _) (Set.image_nonempty.mpr ⟨s, Set.mem_Iic.mpr le_rfl⟩)
      (Set.image_mono (Set.Iic_subset_Iic.mpr le_self_add))

theorem markov_pair {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {y : ℝ} (hy : 0 < y) (s h δ : ℝ≥0) (hhδ : h < δ) :
    P ({ω | Ynr X ((s : ℝ), ω) = -y} ∩ {ω | Ynr X (((s + h : ℝ≥0) : ℝ), ω) = -y}) ≤
      P {ω | Ynr X ((s : ℝ), ω) = -y} *
        (P {ω | X h ω = 0} + P {ω | ∃ u, u < δ ∧ y / 2 < X u ω}) := by
  have hXL := hX.isSNLevy
  set A := {ω | Ynr X ((s : ℝ), ω) = -y} with hAdef
  have hAF : MeasurableSet[𝓕 s] A := by
    have h1 := measurable_Ynr_past 𝓕 P X hX (s : ℝ)
    rw [Real.toNNReal_coe] at h1
    exact h1 (measurableSet_singleton _)
  have hAm : MeasurableSet A := 𝓕.le s _ hAF
  have hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | (fun _ : Ω => s) ω ≤ t}) := by
    intro t
    by_cases hst : s ≤ t
    · have : A ∩ {ω | (fun _ : Ω => s) ω ≤ t} = A := by
        ext ω
        simp [hst]
      rw [this]
      exact 𝓕.mono hst _ hAF
    · have : A ∩ {ω | (fun _ : Ω => s) ω ≤ t} = ∅ := by
        ext ω
        simp [hst]
      rw [this]
      exact @MeasurableSet.empty Ω (𝓕 t)
  set B1 : Set (ℝ≥0 → ℝ) := {f | f h = 0} with hB1
  set B2 : Set (ℝ≥0 → ℝ) := ⋃ r : ℚ, {f | Real.toNNReal r < δ ∧ y / 2 < f (Real.toNNReal r)}
    with hB2
  have hB1m : MeasurableSet B1 := (measurable_pi_apply h) (measurableSet_singleton 0)
  have hB2m : MeasurableSet B2 := by
    refine MeasurableSet.iUnion fun r => ?_
    by_cases hr : Real.toNNReal r < δ
    · simp only [hr, true_and]
      exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · simp only [hr, false_and, Set.setOf_false]
      exact MeasurableSet.empty
  have hb : ∀ ω t, BddAbove ((fun u => X u ω) '' Set.Iic t) := fun ω t =>
    bddAbove_of_cadlag _ (hXL.right_continuous ω) (hXL.left_limits ω) t
  have hsub : A ∩ {ω | Ynr X (((s + h : ℝ≥0) : ℝ), ω) = -y} ⊆
      (A ∩ {ω | (fun u => X ((fun _ : Ω => s) ω + u) ω - X ((fun _ : Ω => s) ω) ω) ∈ B1}) ∪
      (A ∩ {ω | (fun u => X ((fun _ : Ω => s) ω + u) ω - X ((fun _ : Ω => s) ω) ω) ∈ B2}) := by
    rintro ω ⟨hA1, hA2⟩
    by_cases hall : ∀ u, u ≤ h → X (s + u) ω - X s ω < y
    · left
      refine ⟨hA1, ?_⟩
      show X (s + h) ω - X s ω = 0
      have e1 : sSup ((fun u => X u ω) '' Set.Iic s) - X s ω = y := by
        have := hA1
        simp only [hAdef, Set.mem_setOf_eq, Ynr, Real.toNNReal_coe] at this
        linarith
      have e2 : sSup ((fun u => X u ω) '' Set.Iic (s + h)) - X (s + h) ω = y := by
        have := hA2
        simp only [Set.mem_setOf_eq, Ynr, Real.toNNReal_coe] at this
        linarith
      have h3 : sSup ((fun u => X u ω) '' Set.Iic (s + h)) - X (s + h) ω =
          y - (X (s + h) ω - X s ω) := reflect_step (fun u => X u ω) (hb ω) e1 hall
      linarith
    · right
      push Not at hall
      obtain ⟨u, hu, hyu⟩ := hall
      refine ⟨hA1, ?_⟩
      obtain ⟨r, hr1, hr2⟩ := exists_rat_hit (fun u => X (s + u) ω - X s ω) (post_rc hXL s ω)
        ⟨u, lt_of_le_of_lt hu hhδ, by show y / 2 < X (s + u) ω - X s ω; linarith⟩
      exact Set.mem_iUnion.mpr ⟨r, hr1, hr2⟩
  have hc : Measurable (fun _ : Ω => s) := measurable_const
  calc P (A ∩ {ω | Ynr X (((s + h : ℝ≥0) : ℝ), ω) = -y})
      ≤ P (A ∩ {ω | (fun u => X ((fun _ : Ω => s) ω + u) ω - X ((fun _ : Ω => s) ω) ω) ∈ B1}) +
        P (A ∩ {ω | (fun u => X ((fun _ : Ω => s) ω + u) ω - X ((fun _ : Ω => s) ω) ω) ∈ B2}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = P A * P {ω | (fun u => X u ω) ∈ B1} + P A * P {ω | (fun u => X u ω) ∈ B2} := by
        rw [strongMarkov_set 𝓕 P X hX _ hc A hAm hA B1 hB1m,
          strongMarkov_set 𝓕 P X hX _ hc A hAm hA B2 hB2m]
    _ ≤ P A * (P {ω | X h ω = 0} + P {ω | ∃ u, u < δ ∧ y / 2 < X u ω}) := by
        rw [mul_add]
        refine add_le_add le_rfl (mul_le_mul_right (measure_mono ?_) _)
        intro ω hω
        obtain ⟨r, hr1, hr2⟩ := Set.mem_iUnion.mp hω
        exact ⟨_, hr1, hr2⟩

theorem ae_atom_zero {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) :
    ∀ᵐ h ∂(volume.restrict (Set.Ioi (0 : ℝ))), P {ω | X (Real.toNNReal h) ω = 0} = 0 := by
  have hXL := hX.isSNLevy
  have h0 := resolvent_atom_zero 𝓕 P X hX one_pos
  have hj : Measurable (fun p : ℝ × Ω => X (Real.toNNReal p.1) p.2) :=
    (measurable_joint_of_rc X hXL.measurable hXL.right_continuous).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hS : MeasurableSet {p : ℝ × Ω | X (Real.toNNReal p.1) p.2 = 0} :=
    hj (measurableSet_singleton 0)
  haveI := nuq_finite (q := 1) one_pos
  rw [Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)] at h0
  have h1 : ∀ᵐ x ∂(nuq 1), P (Prod.mk x ⁻¹' {p : ℝ × Ω | X (Real.toNNReal p.1) p.2 = 0}) = 0 :=
    h0
  rw [nuq, ae_withDensity_iff (measurable_expWeight 1)] at h1
  filter_upwards [h1] with x hx
  exact hx (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem tendsto_exceed_small {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevy P X) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => P {ω | ∃ u, u < 1 / ((n : ℝ≥0) + 1) ∧ c < X u ω}) atTop (𝓝 0) := by
  set E : ℕ → Set Ω := fun n => {ω | ∃ u, u < 1 / ((n : ℝ≥0) + 1) ∧ c < X u ω} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    measurable_prodMk_right (measurableSet_exceedBefore hX _)
  have hanti : Antitone E := by
    intro n k hnk ω ⟨u, hu, hcu⟩
    refine ⟨u, lt_of_lt_of_le hu ?_, hcu⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
  have hempty : (⋂ n, E n) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have hev : ∀ᶠ r in 𝓝[≥] (0 : ℝ≥0), X r ω < c := by
      have h0 : (fun r => X r ω) 0 < c := by
        show X 0 ω < c
        rw [hX.start_zero ω]
        exact hc
      exact (hX.right_continuous ω 0).eventually (Iio_mem_nhds h0)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ≥0) < u from hu)
    refine ⟨n, fun ⟨v, hv, hcv⟩ => ?_⟩
    have := hsub ⟨bot_le, lt_trans hv hn⟩
    exact absurd hcv (not_lt.mpr (le_of_lt this))
  have h := tendsto_measure_iInter_atTop (μ := P) (fun n => (hEm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at h
  exact h

end Avram2004.Markov92562e40
namespace Avram2004.Markov92562e40

open Filter Topology

theorem density_tendsto {A : Set ℝ} (hA : MeasurableSet A) :
    ∀ᵐ s, Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1) *
        volume (A ∩ Set.Ioc s (s + 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (A.indicator (fun _ => (1 : ℝ≥0∞)) s)) := by
  set f : ℝ → ℝ := A.indicator (fun _ => (1 : ℝ)) with hfdef
  have hf : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).indicator hA
  have hII : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    (hf.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc |>
      fun h => (intervalIntegrable_iff.mpr h)
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf] with s hs
  have hd := hasDerivAt_iff_tendsto_slope.mp (hs 0)
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by positivity
  have hseq : Tendsto (fun n => s + δ n) atTop (𝓝[≠] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (tendsto_const_nhds (x := s)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using this
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have := hδpos n
      intro h
      linarith
  have hlim := hd.comp hseq
  have hval : ∀ n, (slope (fun x => ∫ t in (0 : ℝ)..x, f t) s ∘ fun n => s + δ n) n =
      ((n : ℝ) + 1) * (volume (A ∩ Set.Ioc s (s + δ n))).toReal := by
    intro n
    simp only [Function.comp_apply, slope_def_field]
    have h1 : (∫ t in (0 : ℝ)..s + δ n, f t) - ∫ t in (0 : ℝ)..s, f t =
        ∫ t in s..s + δ n, f t :=
      intervalIntegral.integral_interval_sub_left (hII _ _) (hII _ _)
    have h2 : ∫ t in s..s + δ n, f t = (volume (A ∩ Set.Ioc s (s + δ n))).toReal := by
      rw [intervalIntegral.integral_of_le (by linarith [hδpos n]), hfdef,
        integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply' measurableSet_Ioc]
    rw [h1, h2, add_sub_cancel_left]
    have : δ n = 1 / ((n : ℝ) + 1) := rfl
    rw [this, div_eq_mul_inv, one_div, inv_inv, mul_comm]
  have hlim' : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (volume (A ∩ Set.Ioc s (s + δ n))).toReal)
      atTop (𝓝 (f s)) := hlim.congr hval
  have hlim'' := ENNReal.tendsto_ofReal hlim'
  have hfs : ENNReal.ofReal (f s) = A.indicator (fun _ => (1 : ℝ≥0∞)) s := by
    by_cases h : s ∈ A
    · simp [hfdef, h]
    · simp [hfdef, h]
  rw [hfs] at hlim''
  refine hlim''.congr fun n => ?_
  have hne : volume (A ∩ Set.Ioc s (s + δ n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hne]

end Avram2004.Markov92562e40


