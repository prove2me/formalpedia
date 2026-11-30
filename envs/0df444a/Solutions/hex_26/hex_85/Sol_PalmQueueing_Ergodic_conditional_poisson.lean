-- Prove2me | solution 1 for PalmQueueing.Ergodic.conditional_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:14:32.931655+00:00
-- url     : https://prove2.me/submissions/a74c7e46-022e-42d9-abe8-b387dc716f58

import Mathlib
import Definitions.hex_f7.hex_36.Def_PalmQueueing_Palm_PointProcess
import Definitions.hex_09.hex_59.Def_PalmQueueing_Palm_StochasticIntensity

-- ===== part 1 =====

namespace WatanabeAux
open MeasureTheory Filter Topology
open PalmQueueing.Palm
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω]

lemma count_apply (N : PointProcess Ω) (ω : Ω) {C : Set ℝ} (hC : MeasurableSet C) :
    N.count ω C = ∑' n : ℤ, C.indicator (fun _ => (1 : ℝ≥0∞)) (N.T n ω) := by
  unfold PointProcess.count
  rw [Measure.sum_apply _ hC]
  congr 1; ext n
  rw [Measure.dirac_apply' _ hC]; rfl

lemma measurable_count (N : PointProcess Ω) {C : Set ℝ} (hC : MeasurableSet C) :
    Measurable fun ω => N.count ω C := by
  simp_rw [count_apply N _ hC]
  exact Measurable.ennreal_tsum fun n => (measurable_const.indicator hC).comp (N.measurable_T n)

lemma exists_index_bounds (N : PointProcess Ω) (ω : Ω) (a b : ℝ) :
    ∃ n0 n1 : ℤ, (∀ n, n ≤ n0 → N.T n ω ≤ a) ∧ (∀ n, n1 ≤ n → b < N.T n ω) := by
  have h1 := (N.tendsto_atTop ω).eventually (eventually_gt_atTop b)
  have h0 := (N.tendsto_atBot ω).eventually (eventually_le_atBot a)
  rw [eventually_atTop] at h1; rw [eventually_atBot] at h0
  obtain ⟨n1, hn1⟩ := h1; obtain ⟨n0, hn0⟩ := h0
  exact ⟨n0, n1, hn0, hn1⟩

lemma count_Ioc_lt_top (N : PointProcess Ω) (ω : Ω) (a b : ℝ) :
    N.count ω (Set.Ioc a b) < ∞ := by
  obtain ⟨n0, n1, h0, h1⟩ := exists_index_bounds N ω a b
  rw [count_apply N ω measurableSet_Ioc]
  rw [tsum_eq_sum (s := Finset.Icc n0 n1) ?_]
  · exact ENNReal.sum_lt_top.2 fun n _ => by
      simp only [Set.indicator]; split_ifs <;> simp
  · intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    apply Set.indicator_of_notMem
    rintro ⟨ha, hb⟩
    rcases hn with hn | hn
    · exact absurd (h0 n hn.le) (not_le.2 ha)
    · exact absurd (h1 n hn.le) (not_lt.2 hb)

lemma count_Ioc_ne_top (N : PointProcess Ω) (ω : Ω) (a b : ℝ) :
    N.count ω (Set.Ioc a b) ≠ ∞ := (count_Ioc_lt_top N ω a b).ne

lemma count_Ioc_add (N : PointProcess Ω) (ω : Ω) {a t t' : ℝ} (h1 : a ≤ t) (h2 : t ≤ t') :
    N.count ω (Set.Ioc a t') = N.count ω (Set.Ioc a t) + N.count ω (Set.Ioc t t') := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc h1 h2]
  exact measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc

/-- the compensator `Λ(s,t) = ∫_{(s,t]} λ`. -/
noncomputable def Lam (lamProc : ℝ → Ω → ℝ) (s t : ℝ) (ω : Ω) : ℝ :=
  ∫ r in Set.Ioc s t, lamProc r ω

lemma stronglyMeasurable_Lam {lamProc : ℝ → Ω → ℝ}
    (hjoint : Measurable fun p : ℝ × Ω => lamProc p.1 p.2) (s t : ℝ) :
    StronglyMeasurable (Lam lamProc s t) := by
  have : StronglyMeasurable (Function.uncurry fun (ω : Ω) (r : ℝ) => lamProc r ω) :=
    (hjoint.comp measurable_swap).stronglyMeasurable
  exact this.integral_prod_right (ν := volume.restrict (Set.Ioc s t))

lemma Lam_nonneg {lamProc : ℝ → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ lamProc t ω) (s t : ℝ) (ω : Ω) :
    0 ≤ Lam lamProc s t ω :=
  setIntegral_nonneg measurableSet_Ioc (fun r _ => hnn r ω)

lemma Lam_add {lamProc : ℝ → Ω → ℝ}
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (ω : Ω) {a t t' : ℝ} (h1 : a ≤ t) (h2 : t ≤ t') :
    Lam lamProc a t' ω = Lam lamProc a t ω + Lam lamProc t t' ω := by
  unfold Lam
  rw [← Set.Ioc_union_Ioc_eq_Ioc h1 h2]
  exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hloc _ _ _) (hloc _ _ _)

lemma Lam_mono {lamProc : ℝ → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ lamProc t ω)
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (ω : Ω) {a b s t : ℝ} (h1 : a ≤ s) (h2 : t ≤ b) :
    Lam lamProc s t ω ≤ Lam lamProc a b ω := by
  unfold Lam
  apply setIntegral_mono_set (hloc a b ω)
  · exact Filter.Eventually.of_forall (fun r => hnn r ω)
  · exact (Set.Ioc_subset_Ioc h1 h2).eventuallyLE

section intensity
variable (P : Measure Ω) (N : PointProcess Ω) (H : History Ω) (lamProc : ℝ → Ω → ℝ)

lemma trim_eq (hint : HasIntensity H N P lamProc) {s t : ℝ} (hst : s ≤ t) :
    (P.withDensity fun ω => N.count ω (Set.Ioc s t)).trim (H.le_top s) =
      (P.withDensity fun ω => ENNReal.ofReal (Lam lamProc s t ω)).trim (H.le_top s) := by
  refine @Measure.ext _ (H.F s) _ _ fun S hS => ?_
  rw [trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hS,
    withDensity_apply _ (H.le_top s _ hS), withDensity_apply _ (H.le_top s _ hS),
    ← lintegral_indicator (H.le_top s _ hS), ← lintegral_indicator (H.le_top s _ hS)]
  have := hint.2.2 s t hst S hS
  have e1 : ∀ f : Ω → ℝ≥0∞, (fun ω => S.indicator (fun _ => (1 : ℝ≥0∞)) ω * f ω) =
      S.indicator f := by
    intro f; funext ω; by_cases h : ω ∈ S <;> simp [h]
  rw [e1, e1] at this
  exact this

lemma lintegral_mul_count_eq (hint : HasIntensity H N P lamProc)
    (hjoint : Measurable fun p : ℝ × Ω => lamProc p.1 p.2) {s t : ℝ} (hst : s ≤ t)
    (f : Ω → ℝ≥0∞) (hf : Measurable[H.F s] f) :
    ∫⁻ ω, f ω * N.count ω (Set.Ioc s t) ∂P =
      ∫⁻ ω, f ω * ENNReal.ofReal (Lam lamProc s t ω) ∂P := by
  have h1 := lintegral_withDensity_eq_lintegral_mul P (measurable_count N (C := Set.Ioc s t) measurableSet_Ioc)
    (hf.mono (H.le_top s) le_rfl)
  have h2 := lintegral_withDensity_eq_lintegral_mul P
    ((stronglyMeasurable_Lam hjoint s t).measurable.ennreal_ofReal)
    (hf.mono (H.le_top s) le_rfl)
  simp only [Pi.mul_apply] at h1 h2
  simp_rw [mul_comm (f _)]
  rw [← h1, ← h2, ← lintegral_trim (H.le_top s) hf, ← lintegral_trim (H.le_top s) hf,
    trim_eq P N H lamProc hint hst]

lemma integral_smul_count_eq (hint : HasIntensity H N P lamProc)
    (hjoint : Measurable fun p : ℝ × Ω => lamProc p.1 p.2)
    (hnn : ∀ t ω, 0 ≤ lamProc t ω) {s t : ℝ} (hst : s ≤ t)
    (Y : Ω → ℂ) (hY : StronglyMeasurable[H.F s] Y) :
    ∫ ω, (N.count ω (Set.Ioc s t)).toReal • Y ω ∂P =
      ∫ ω, Lam lamProc s t ω • Y ω ∂P := by
  have m1 : Measurable fun ω => (N.count ω (Set.Ioc s t)).toNNReal :=
    (measurable_count N measurableSet_Ioc).ennreal_toNNReal
  have m2 : Measurable fun ω => (Lam lamProc s t ω).toNNReal :=
    (stronglyMeasurable_Lam hjoint s t).measurable.real_toNNReal
  have h1 := integral_withDensity_eq_integral_smul (μ := P) m1 Y
  have h2 := integral_withDensity_eq_integral_smul (μ := P) m2 Y
  have e1 : (fun ω => ((N.count ω (Set.Ioc s t)).toNNReal : ℝ≥0∞)) =
      fun ω => N.count ω (Set.Ioc s t) := by
    funext ω; exact ENNReal.coe_toNNReal (count_Ioc_ne_top N ω s t)
  have e2 : (fun ω => ((Lam lamProc s t ω).toNNReal : ℝ≥0∞)) =
      fun ω => ENNReal.ofReal (Lam lamProc s t ω) := rfl
  rw [e1] at h1; rw [e2] at h2
  have e3 : ∀ ω, (N.count ω (Set.Ioc s t)).toNNReal • Y ω =
      (N.count ω (Set.Ioc s t)).toReal • Y ω := fun ω => rfl
  have e4 : ∀ ω, (Lam lamProc s t ω).toNNReal • Y ω = Lam lamProc s t ω • Y ω := by
    intro ω
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Lam_nonneg hnn s t ω)]
  simp_rw [e3] at h1; simp_rw [e4] at h2
  rw [← h1, ← h2, integral_trim (H.le_top s) hY, integral_trim (H.le_top s) hY,
    trim_eq P N H lamProc hint hst]

end intensity

end WatanabeAux

-- ===== part 2 =====

namespace WatanabeAux
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {Ω : Type*}

lemma aesm_of_tendsto {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, AEStronglyMeasurable[G] (X n) P)
    (hlim : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    AEStronglyMeasurable[G] Y P := by
  choose g hg hXg using hX
  refine ⟨fun ω => limUnder atTop (fun n => g n ω), ?_, ?_⟩
  · exact @StronglyMeasurable.limUnder ℕ Ω ℝ G _ _ atTop _ g _ _ hg
  · have : ∀ᵐ ω ∂P, ∀ n, X n ω = g n ω := ae_all_iff.2 hXg
    filter_upwards [this] with ω hω
    have h2 : Tendsto (fun n => g n ω) atTop (𝓝 (Y ω)) := by
      have := hlim ω
      simp_rw [hω] at this
      exact this
    exact h2.limUnder_eq.symm

section fub
variable {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P]
  (g : ℝ → Ω → ℝ) (hg : Measurable fun p : ℝ × Ω => g p.1 p.2)
  (hgG : ∀ r, StronglyMeasurable[G] (g r)) (M : ℝ) (hgb : ∀ r ω, |g r ω| ≤ M) (s t : ℝ)

include hg hgb in
lemma integrable_prod_aux (φ : Ω → ℝ) (hφ : Integrable φ P) :
    Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) => φ ω * g r ω)
      (P.prod (volume.restrict (Set.Ioc s t))) := by
  have hb : Integrable (fun z : Ω × ℝ => ‖φ z.1‖ * (fun _ : ℝ => M) z.2)
      (P.prod (volume.restrict (Set.Ioc s t))) :=
    hφ.norm.mul_prod (integrable_const M)
  refine hb.mono' ?_ ?_
  · exact (hφ.1.comp_fst).mul (hg.comp measurable_swap).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hgb z.2 z.1) (norm_nonneg _)

include hg hgb hgG hG in
lemma integral_mul_eq_condExp (φ : Ω → ℝ) (hφ : Integrable φ P) :
    ∫ ω, φ ω * (∫ r in Set.Ioc s t, g r ω) ∂P =
      ∫ ω, (P[φ|G]) ω * (∫ r in Set.Ioc s t, g r ω) ∂P := by
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_prod_aux P g hg M hgb s t φ hφ),
    integral_integral_swap (integrable_prod_aux P g hg M hgb s t _ integrable_condExp)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hgr : Integrable (g r) P := by
    refine Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      M (Eventually.of_forall fun ω => ?_)
    simpa [Real.norm_eq_abs] using hgb r ω
  have hint : Integrable (φ * g r) P :=
    hφ.mul_bdd (hgr.1) (c := M) (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hgb r ω)
  have h1 := condExp_mul_of_stronglyMeasurable_right (m := G) (μ := P) (hgG r) hint hφ
  have h2 := integral_condExp (μ := P) (f := φ * g r) hG
  calc ∫ ω, φ ω * g r ω ∂P = ∫ ω, (φ * g r) ω ∂P := rfl
    _ = ∫ ω, (P[φ * g r|G]) ω ∂P := h2.symm
    _ = ∫ ω, (P[φ|G] * g r) ω ∂P := integral_congr_ae h1
    _ = _ := rfl

include hg hgb hgG hG in
lemma aesm_setIntegral_of_bdd :
    AEStronglyMeasurable[G] (fun ω => ∫ r in Set.Ioc s t, g r ω) P := by
  set Y : Ω → ℝ := fun ω => ∫ r in Set.Ioc s t, g r ω with hYdef
  have hYm : StronglyMeasurable Y := by
    have : StronglyMeasurable (Function.uncurry fun (ω : Ω) (r : ℝ) => g r ω) :=
      (hg.comp measurable_swap).stronglyMeasurable
    exact this.integral_prod_right (ν := volume.restrict (Set.Ioc s t))
  have hYb : ∀ ω, ‖Y ω‖ ≤ M * volume.real (Set.Ioc s t) := fun ω =>
    norm_setIntegral_le_of_norm_le_const (by simp) (fun r _ => by
      simpa [Real.norm_eq_abs] using hgb r ω)
  have hYi : Integrable Y P :=
    Integrable.of_bound hYm.aestronglyMeasurable _ (Eventually.of_forall hYb)
  refine ⟨P[Y|G], stronglyMeasurable_condExp, ?_⟩
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun S _ _ => hYi.integrableOn)
    (fun S _ _ => integrable_condExp.integrableOn) (fun S hS _ => ?_)
  have hSi : Integrable (S.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hS
  have e1 : ∀ F : Ω → ℝ, ∫ ω in S, F ω ∂P = ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω * F ω ∂P := by
    intro F
    rw [← integral_indicator hS]
    congr 1; funext ω; by_cases h : ω ∈ S <;> simp [h]
  rw [e1, e1, integral_mul_eq_condExp hG P g hg hgG M hgb s t _ hSi]
  set h := P[S.indicator (fun _ => (1 : ℝ))|G]
  -- RHS
  have hb1 : ∀ᵐ ω ∂P, ‖S.indicator (fun _ => (1 : ℝ)) ω‖ ≤ 1 :=
    Eventually.of_forall fun ω => by by_cases hω : ω ∈ S <;> simp [hω]
  have hint1 : Integrable (S.indicator (fun _ => (1 : ℝ)) * P[Y|G]) P :=
    integrable_condExp.bdd_mul hSi.1 hb1
  have k1 := condExp_mul_of_stronglyMeasurable_right (m := G) (μ := P)
    (stronglyMeasurable_condExp (f := Y)) hint1 hSi
  have hint2 : Integrable (h * Y) P :=
    integrable_condExp.mul_bdd hYi.1 (Eventually.of_forall hYb)
  have k2 := condExp_mul_of_stronglyMeasurable_left (m := G) (μ := P)
    (stronglyMeasurable_condExp (f := S.indicator (fun _ => (1 : ℝ)))) hint2 hYi
  calc ∫ ω, h ω * Y ω ∂P = ∫ ω, (h * Y) ω ∂P := rfl
    _ = ∫ ω, (P[h * Y|G]) ω ∂P := (integral_condExp hG).symm
    _ = ∫ ω, (h * P[Y|G]) ω ∂P := integral_congr_ae k2
    _ = ∫ ω, (P[S.indicator (fun _ => (1 : ℝ)) * P[Y|G]|G]) ω ∂P := (integral_congr_ae k1).symm
    _ = ∫ ω, (S.indicator (fun _ => (1 : ℝ)) * P[Y|G]) ω ∂P := integral_condExp hG
    _ = _ := rfl

end fub

end WatanabeAux

-- ===== part 3 =====

namespace WatanabeAux
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

lemma aesm_mono {Ω β : Type*} [TopologicalSpace β] {m m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → β} (h : m ≤ m') (hf : AEStronglyMeasurable[m] f P) :
    AEStronglyMeasurable[m'] f P := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨g, hg.mono h, he⟩

/-- `c = e^{iu} - 1` -/
lemma re_c (u : ℝ) : (Complex.exp (Complex.I * u) - 1).re = Real.cos u - 1 := by
  rw [Complex.sub_re, mul_comm, Complex.exp_ofReal_mul_I_re]; simp

lemma norm_c_le (u : ℝ) : ‖Complex.exp (Complex.I * u) - 1‖ ≤ 2 := by
  calc ‖Complex.exp (Complex.I * u) - 1‖ ≤ ‖Complex.exp (Complex.I * u)‖ + ‖(1:ℂ)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal]; norm_num

lemma norm_exp_c_mul_le (u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp ((Complex.exp (Complex.I * u) - 1) * x)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have : ((Complex.exp (Complex.I * u) - 1) * x).re = (Real.cos u - 1) * x := by
    rw [Complex.re_mul_ofReal, re_c]
  rw [this, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.cos_le_one u]) hx

lemma norm_exp_neg_c_mul_le (u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-(Complex.exp (Complex.I * u) - 1) * x)‖ ≤ Real.exp (2 * x) := by
  rw [Complex.norm_exp]
  have : (-(Complex.exp (Complex.I * u) - 1) * x).re = (1 - Real.cos u) * x := by
    rw [Complex.re_mul_ofReal, Complex.neg_re, re_c]; ring
  rw [this, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos u]) hx

lemma norm_exp_sub_one_le_all (z : ℂ) : ‖Complex.exp z - 1‖ ≤ (Real.exp ‖z‖ + 2) * ‖z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · calc ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz
      _ ≤ (Real.exp ‖z‖ + 2) * ‖z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        linarith [Real.exp_pos ‖z‖]
  · rw [not_le] at hz
    calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp ‖z‖ + 1 := by
        rw [norm_one]; linarith [Complex.norm_exp_le_exp_norm z]
      _ ≤ (Real.exp ‖z‖ + 2) * ‖z‖ := by
        nlinarith [Real.exp_pos ‖z‖]

/-- the jump error `f(x) = e^{iux} - 1 - c x`. -/
lemma jump_err_bound (u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (Complex.I * u * x) - 1 - (Complex.exp (Complex.I * u) - 1) * x‖ ≤
      (|u| + 2) * x := by
  have h1 : ‖Complex.exp (Complex.I * u * x) - 1‖ ≤ |u| * x := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * x)
    rw [Complex.ofReal_mul, ← mul_assoc] at this
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx] at this
    exact this
  have h2 : ‖(Complex.exp (Complex.I * u) - 1) * x‖ ≤ 2 * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (norm_c_le u) hx
  calc _ ≤ ‖Complex.exp (Complex.I * u * x) - 1‖ + ‖(Complex.exp (Complex.I * u) - 1) * x‖ :=
        norm_sub_le _ _
    _ ≤ |u| * x + 2 * x := add_le_add h1 h2
    _ = (|u| + 2) * x := by ring

lemma jump_err_zero (u : ℝ) : Complex.exp (Complex.I * u * (0:ℝ)) - 1 -
    (Complex.exp (Complex.I * u) - 1) * (0:ℝ) = 0 := by simp

lemma jump_err_one (u : ℝ) : Complex.exp (Complex.I * u * (1:ℝ)) - 1 -
    (Complex.exp (Complex.I * u) - 1) * (1:ℝ) = 0 := by simp

/-- the drift error `g(x) = e^{-cx}(1 + cx) - 1`. -/
lemma drift_err_small (u : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1/2) :
    ‖Complex.exp (-(Complex.exp (Complex.I * u) - 1) * x) *
        (1 + (Complex.exp (Complex.I * u) - 1) * x) - 1‖ ≤ 12 * x ^ 2 := by
  set z : ℂ := -(Complex.exp (Complex.I * u) - 1) * x with hz
  have hzn : ‖z‖ ≤ 2 * x := by
    rw [hz, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (norm_c_le u) hx
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have e : Complex.exp z * (1 + (Complex.exp (Complex.I * u) - 1) * x) - 1 =
      (Complex.exp z - 1 - z) - z * (Complex.exp z - 1) := by
    have : (Complex.exp (Complex.I * u) - 1) * x = -z := by rw [hz]; ring
    rw [this]; ring
  rw [e]
  calc _ ≤ ‖Complex.exp z - 1 - z‖ + ‖z * (Complex.exp z - 1)‖ := norm_sub_le _ _
    _ ≤ ‖z‖ ^ 2 + ‖z‖ * (2 * ‖z‖) := by
        rw [norm_mul]
        exact add_le_add (Complex.norm_exp_sub_one_sub_id_le hz1)
          (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hz1) (norm_nonneg _))
    _ = 3 * ‖z‖ ^ 2 := by ring
    _ ≤ 3 * (2 * x) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg z) hzn 2
        linarith
    _ = 12 * x ^ 2 := by ring

lemma drift_err_bound (u : ℝ) {x K : ℝ} (hx : 0 ≤ x) (hxK : x ≤ K) :
    ‖Complex.exp (-(Complex.exp (Complex.I * u) - 1) * x) *
        (1 + (Complex.exp (Complex.I * u) - 1) * x) - 1‖ ≤ (4 * Real.exp (2 * K) + 4) * x := by
  set z : ℂ := -(Complex.exp (Complex.I * u) - 1) * x with hz
  have hzn : ‖z‖ ≤ 2 * x := by
    rw [hz, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (norm_c_le u) hx
  have e : Complex.exp z * (1 + (Complex.exp (Complex.I * u) - 1) * x) - 1 =
      (Complex.exp z - 1) - z * Complex.exp z := by
    have : (Complex.exp (Complex.I * u) - 1) * x = -z := by rw [hz]; ring
    rw [this]; ring
  rw [e]
  have hE : Real.exp ‖z‖ ≤ Real.exp (2 * K) := Real.exp_le_exp.2 (by linarith)
  calc _ ≤ ‖Complex.exp z - 1‖ + ‖z * Complex.exp z‖ := norm_sub_le _ _
    _ ≤ (Real.exp ‖z‖ + 2) * ‖z‖ + ‖z‖ * Real.exp ‖z‖ := by
        rw [norm_mul]
        exact add_le_add (norm_exp_sub_one_le_all z)
          (mul_le_mul_of_nonneg_left (Complex.norm_exp_le_exp_norm z) (norm_nonneg _))
    _ = (2 * Real.exp ‖z‖ + 2) * ‖z‖ := by ring
    _ ≤ (2 * Real.exp (2 * K) + 2) * (2 * x) := by
        apply mul_le_mul (by linarith) hzn (norm_nonneg _)
        linarith [Real.exp_pos (2 * K)]
    _ = (4 * Real.exp (2 * K) + 4) * x := by ring

end WatanabeAux

-- ===== part 4 =====

namespace WatanabeAux
open MeasureTheory Filter Topology PalmQueueing.Palm
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

variable {Ω : Type*}

lemma aesm_Lam {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P]
    {lamProc : ℝ → Ω → ℝ} (hjoint : Measurable fun p : ℝ × Ω => lamProc p.1 p.2)
    (hGm : ∀ t, Measurable[G] (lamProc t)) (hnn : ∀ t ω, 0 ≤ lamProc t ω)
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (s t : ℝ) : AEStronglyMeasurable[G] (Lam lamProc s t) P := by
  refine aesm_of_tendsto P (fun (n : ℕ) ω => ∫ r in Set.Ioc s t, min (lamProc r ω) (n:ℝ)) _
    (fun n => ?_) (fun ω => ?_)
  · refine aesm_setIntegral_of_bdd hG P (fun r ω => min (lamProc r ω) (n:ℝ))
      (hjoint.min measurable_const) (fun r => ((hGm r).min measurable_const).stronglyMeasurable) n
      (fun r ω => ?_) s t
    rw [abs_le]
    exact ⟨by linarith [le_min (hnn r ω) n.cast_nonneg, (n.cast_nonneg : (0:ℝ) ≤ n)],
      min_le_right _ _⟩
  · unfold Lam
    apply tendsto_integral_of_dominated_convergence (fun r => lamProc r ω)
    · intro n
      exact ((hjoint.comp (measurable_id.prodMk measurable_const)).min
        measurable_const).aestronglyMeasurable
    · exact hloc s t ω
    · intro n
      exact Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnn r ω) n.cast_nonneg)]
        exact min_le_left _ _
    · exact Eventually.of_forall fun r => tendsto_atTop_of_eventually_const (i₀ := ⌈lamProc r ω⌉₊)
        (fun n hn => min_eq_left (le_trans (Nat.le_ceil _) (by exact_mod_cast hn)))

/-- uniform grid -/
noncomputable def grid (a b : ℝ) (m k : ℕ) : ℝ := a + k * ((b - a) / m)

lemma grid_zero (a b : ℝ) (m : ℕ) : grid a b m 0 = a := by simp [grid]

lemma grid_succ_sub (a b : ℝ) (m k : ℕ) : grid a b m (k+1) - grid a b m k = (b - a) / m := by
  simp only [grid]; push_cast; ring

lemma grid_ge (a b : ℝ) (hab : a ≤ b) (m k : ℕ) : a ≤ grid a b m k := by
  unfold grid
  have : 0 ≤ (k:ℝ) * ((b - a) / m) :=
    mul_nonneg k.cast_nonneg (div_nonneg (by linarith) m.cast_nonneg)
  linarith

lemma grid_le_succ (a b : ℝ) (hab : a ≤ b) (m k : ℕ) : grid a b m k ≤ grid a b m (k+1) := by
  have := grid_succ_sub a b m k
  have : 0 ≤ (b - a) / m := div_nonneg (by linarith) m.cast_nonneg
  linarith

lemma grid_le (a b : ℝ) (hab : a ≤ b) (m k : ℕ) (hk : k ≤ m) : grid a b m k ≤ b := by
  unfold grid
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hab]
  · have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have : (k:ℝ) * ((b - a) / m) ≤ b - a := by
      rw [mul_div_assoc', div_le_iff₀ hm']
      have : (k:ℝ) ≤ m := by exact_mod_cast hk
      nlinarith
    linarith

lemma grid_last (a b : ℝ) {m : ℕ} (hm : m ≠ 0) : grid a b m m = b := by
  unfold grid
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp; ring

lemma grid_le_last (a b : ℝ) (hab : a ≤ b) (m : ℕ) : grid a b m m ≤ b :=
  grid_le a b hab m m le_rfl

section count
variable [MeasurableSpace Ω]

lemma count_cell_zero_or_one (N : PointProcess Ω) (ω : Ω) (a b : ℝ) :
    ∃ δ > 0, ∀ x y : ℝ, a ≤ x → y ≤ b → y - x < δ →
      N.count ω (Set.Ioc x y) = 0 ∨ N.count ω (Set.Ioc x y) = 1 := by
  obtain ⟨n0, n1, h0, h1⟩ := exists_index_bounds N ω a b
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ n ∈ Finset.Ico n0 n1, δ ≤ N.T (n+1) ω - N.T n ω := by
    by_cases hne : (Finset.Ico n0 n1).Nonempty
    · obtain ⟨n', _, hmin⟩ :=
        (Finset.Ico n0 n1).exists_min_image (fun n => N.T (n+1) ω - N.T n ω) hne
      exact ⟨_, sub_pos.2 (N.strictMono ω (lt_add_one n')), hmin⟩
    · exact ⟨1, one_pos, fun n hn => absurd ⟨n, hn⟩ hne⟩
  refine ⟨δ, hδ, fun x y hax hyb hxy => ?_⟩
  have key : ∀ n n', n < n' → N.T n ω ∈ Set.Ioc x y → N.T n' ω ∈ Set.Ioc x y → False := by
    intro n n' hnn' hn hn'
    have hn0 : n0 < n := by
      by_contra h; push Not at h
      have := h0 n h; linarith [hn.1]
    have hn1 : n' < n1 := by
      by_contra h; push Not at h
      have := h1 n' h; linarith [hn'.2]
    have hmem : n ∈ Finset.Ico n0 n1 := Finset.mem_Ico.2 ⟨hn0.le, by omega⟩
    have h2 := hδle n hmem
    have h3 : N.T (n+1) ω ≤ N.T n' ω := (N.strictMono ω).monotone (by omega)
    linarith [hn.1, hn'.2]
  rw [count_apply N ω measurableSet_Ioc]
  by_cases hex : ∃ n, N.T n ω ∈ Set.Ioc x y
  · obtain ⟨n, hn⟩ := hex
    right
    rw [tsum_eq_single n]
    · simp [hn]
    · intro n' hne
      apply Set.indicator_of_notMem
      intro hn'
      rcases lt_or_gt_of_ne hne with h | h
      · exact key n' n h hn' hn
      · exact key n n' h hn hn'
  · left
    push Not at hex
    simp [Set.indicator_of_notMem (hex _)]

end count

lemma Lam_cells_small {lamProc : ℝ → Ω → ℝ}
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (ω : Ω) (a b : ℝ) (hab : a ≤ b) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x < δ → Lam lamProc x y ω < ε := by
  intro ε hε
  set F : ℝ → ℝ := fun t => ∫ r in a..t, lamProc r ω
  have hcont : ContinuousOn F (Set.Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (f := fun r => lamProc r ω) (by
        rw [Set.uIcc_of_le hab]
        exact (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).2 (hloc a b ω))
    rwa [Set.uIcc_of_le hab] at this
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδF⟩ := huc ε hε
  refine ⟨δ, hδ, fun x y hax hxy hyb hd => ?_⟩
  have hx : x ∈ Set.Icc a b := ⟨hax, hxy.trans hyb⟩
  have hy : y ∈ Set.Icc a b := ⟨hax.trans hxy, hyb⟩
  have := hδF y hy x hx (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; exact hd)
  have hII : ∀ p q : ℝ, IntervalIntegrable (fun r => lamProc r ω) volume p q := by
    intro p q
    rcases le_total p q with h | h
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).2 (hloc p q ω)
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).2 (hloc q p ω)).symm
  have e : F y - F x = Lam lamProc x y ω := by
    simp only [F]
    rw [intervalIntegral.integral_interval_sub_left (hII a y) (hII a x),
      intervalIntegral.integral_of_le hxy]
    rfl
  rw [Real.dist_eq, e] at this
  exact lt_of_abs_lt this

end WatanabeAux

-- ===== part 5 =====

namespace WatanabeAux
open MeasureTheory Filter Topology PalmQueueing.Palm
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

variable {Ω : Type*}

section defs
variable [MeasurableSpace Ω]

noncomputable def nR (N : PointProcess Ω) (ω : Ω) (s t : ℝ) : ℝ := (N.count ω (Set.Ioc s t)).toReal
noncomputable def cc (u : ℝ) : ℂ := Complex.exp (Complex.I * u) - 1
noncomputable def Vf (N : PointProcess Ω) (lamProc : ℝ → Ω → ℝ) (u a t : ℝ) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * u * nR N ω a t) * Complex.exp (-(cc u) * Lam lamProc a t ω)
noncomputable def jerr (u x : ℝ) : ℂ := Complex.exp (Complex.I * u * x) - 1 - cc u * x
noncomputable def derr (u x : ℝ) : ℂ := Complex.exp (-(cc u) * x) * (1 + cc u * x) - 1

lemma nR_nonneg (N : PointProcess Ω) (ω : Ω) (s t : ℝ) : 0 ≤ nR N ω s t := ENNReal.toReal_nonneg

lemma nR_add (N : PointProcess Ω) (ω : Ω) {a s t : ℝ} (h1 : a ≤ s) (h2 : s ≤ t) :
    nR N ω a t = nR N ω a s + nR N ω s t := by
  unfold nR
  rw [count_Ioc_add N ω h1 h2, ENNReal.toReal_add (count_Ioc_ne_top _ _ _ _)
    (count_Ioc_ne_top _ _ _ _)]

lemma nR_self (N : PointProcess Ω) (ω : Ω) (a : ℝ) : nR N ω a a = 0 := by
  simp [nR]

lemma Lam_self (lamProc : ℝ → Ω → ℝ) (ω : Ω) (a : ℝ) : Lam lamProc a a ω = 0 := by
  simp [Lam]

lemma measurable_nR (N : PointProcess Ω) (s t : ℝ) : Measurable fun ω => nR N ω s t :=
  (measurable_count N measurableSet_Ioc).ennreal_toReal

lemma Vf_self (N : PointProcess Ω) (lamProc : ℝ → Ω → ℝ) (u a : ℝ) (ω : Ω) :
    Vf N lamProc u a a ω = 1 := by
  simp [Vf, nR_self, Lam_self]

lemma Vf_step (N : PointProcess Ω) {lamProc : ℝ → Ω → ℝ}
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (u : ℝ) (ω : Ω) {a s t : ℝ} (h1 : a ≤ s) (h2 : s ≤ t) :
    Vf N lamProc u a t ω = Vf N lamProc u a s ω * Complex.exp (Complex.I * u * nR N ω s t) *
      Complex.exp (-(cc u) * Lam lamProc s t ω) := by
  unfold Vf
  rw [nR_add N ω h1 h2, Lam_add hloc ω h1 h2]
  push_cast
  rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  ring

lemma norm_Vf_le (N : PointProcess Ω) {lamProc : ℝ → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ lamProc t ω)
    (u a t : ℝ) (ω : Ω) : ‖Vf N lamProc u a t ω‖ ≤ Real.exp (2 * Lam lamProc a t ω) := by
  unfold Vf
  rw [norm_mul, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact norm_exp_neg_c_mul_le u (Lam_nonneg hnn a t ω)

lemma step_identity (u n L : ℝ) :
    Complex.exp (Complex.I * u * n) * Complex.exp (-(cc u) * L) - 1 =
      cc u * Complex.exp (-(cc u) * L) * (n - L) +
        (jerr u n * Complex.exp (-(cc u) * L) + derr u L) := by
  unfold jerr derr; ring

end defs

section core
variable {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (N : PointProcess Ω) (H : History Ω)
  {lamProc : ℝ → Ω → ℝ}
  (hGH : ∀ t, G ≤ H.F t)
  (hNH : ∀ s t, Measurable[H.F t] fun ω => N.count ω (Set.Ioc s t))
  (hjoint : Measurable fun p : ℝ × Ω => lamProc p.1 p.2)
  (hGm : ∀ t, Measurable[G] (lamProc t))
  (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
  (hint : HasIntensity H N P lamProc)
  (u a b : ℝ) (hab : a ≤ b)
  (Z : Ω → ℂ) (hZ : AEStronglyMeasurable[H.F a] Z P) (K : ℝ) (hK : 0 ≤ K)
  (hgood : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1 ∧ (Z ω ≠ 0 → Lam lamProc a b ω ≤ K))

include hint hjoint hgood hZ hloc in
lemma integrable_Z_nR {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    Integrable (fun ω => ‖Z ω‖ * nR N ω s t) P := by
  have hnn := hint.1
  obtain ⟨Z', hZ'm, hZZ'⟩ := hZ
  have hf : Measurable[H.F s] (fun ω => ‖Z' ω‖ₑ) :=
    measurable_enorm.comp (hZ'm.mono (H.mono a s has)).measurable
  have heq := lintegral_mul_count_eq P N H lamProc hint hjoint hst _ hf
  refine ⟨?_, ?_⟩
  · exact ((aesm_mono (H.le_top a) ⟨Z', hZ'm, hZZ'⟩).norm).mul
      (measurable_nR N s t).aestronglyMeasurable
  · unfold HasFiniteIntegral
    have e1 : ∀ᵐ ω ∂P, ‖‖Z ω‖ * nR N ω s t‖ₑ = ‖Z' ω‖ₑ * N.count ω (Set.Ioc s t) := by
      filter_upwards [hZZ'] with ω hω
      rw [enorm_mul, hω, enorm_norm, nR, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (count_Ioc_ne_top _ _ _ _)]
    rw [lintegral_congr_ae e1, heq]
    calc ∫⁻ ω, ‖Z' ω‖ₑ * ENNReal.ofReal (Lam lamProc s t ω) ∂P ≤ ∫⁻ _, ENNReal.ofReal K ∂P := by
          apply lintegral_mono_ae
          filter_upwards [hgood, hZZ'] with ω hg hω
          rw [← hω]
          by_cases hz : Z ω = 0
          · simp [hz]
          · have h1 : ‖Z ω‖ₑ ≤ 1 := by
              rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_one.2 hg.1
            have h2 : ENNReal.ofReal (Lam lamProc s t ω) ≤ ENNReal.ofReal K :=
              ENNReal.ofReal_le_ofReal ((Lam_mono hnn hloc ω has htb).trans (hg.2 hz))
            have := mul_le_mul' h1 h2
            rwa [one_mul] at this
      _ < ∞ := by simp

include hint hjoint hgood hZ hloc hK in
lemma integrable_Z_Lam {s t : ℝ} (has : a ≤ s) (htb : t ≤ b) :
    Integrable (fun ω => ‖Z ω‖ * Lam lamProc s t ω) P := by
  have hnn := hint.1
  refine Integrable.of_bound (((aesm_mono (H.le_top a) hZ).norm).mul
      (stronglyMeasurable_Lam hjoint s t).aestronglyMeasurable) K ?_
  filter_upwards [hgood] with ω hg
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Lam_nonneg hnn s t ω))]
  by_cases hz : Z ω = 0
  · simp [hz, hK]
  · calc ‖Z ω‖ * Lam lamProc s t ω ≤ 1 * K := by
          apply mul_le_mul hg.1 ((Lam_mono hnn hloc ω has htb).trans (hg.2 hz))
            (Lam_nonneg hnn s t ω) zero_le_one
      _ = K := one_mul K

/-- the weight `A = c Z V(s) e^{-cΛ(s,t)}` -/
noncomputable def Aw (N : PointProcess Ω) (lamProc : ℝ → Ω → ℝ) (u a : ℝ) (Z : Ω → ℂ) (s t : ℝ)
    (ω : Ω) : ℂ :=
  cc u * Z ω * Vf N lamProc u a s ω * Complex.exp (-(cc u) * Lam lamProc s t ω)

include hint hjoint hGH hGm hloc hNH hZ in
lemma aesm_Aw {s t : ℝ} (has : a ≤ s) :
    AEStronglyMeasurable[H.F s] (Aw N lamProc u a Z s t) P := by
  have hnn := hint.1
  have hG : G ≤ mΩ := (hGH 0).trans (H.le_top 0)
  have hZs : AEStronglyMeasurable[H.F s] Z P := aesm_mono (H.mono a s has) hZ
  have hL : ∀ s' t', AEStronglyMeasurable[H.F s] (fun ω => (Lam lamProc s' t' ω : ℂ)) P :=
    fun s' t' => Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aesm_mono (hGH s) (aesm_Lam hG P hjoint hGm hnn hloc s' t'))
  have hn : StronglyMeasurable[H.F s] (fun ω => (nR N ω a s : ℂ)) :=
    (Complex.measurable_ofReal.comp (hNH a s).ennreal_toReal).stronglyMeasurable
  have hE1 : AEStronglyMeasurable[H.F s]
      (fun ω => Complex.exp (Complex.I * u * nR N ω a s)) P :=
    Complex.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const (b := Complex.I * u)).mul hn.aestronglyMeasurable)
  have hE : ∀ s' t', AEStronglyMeasurable[H.F s]
      (fun ω => Complex.exp (-(cc u) * Lam lamProc s' t' ω)) P := fun s' t' =>
    Complex.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const (b := -(cc u))).mul (hL s' t'))
  exact ((aestronglyMeasurable_const.mul hZs).mul (hE1.mul (hE a s))).mul (hE s t)

include hint hgood hloc in
lemma norm_Aw_le {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ∀ᵐ ω ∂P, ‖Aw N lamProc u a Z s t ω‖ ≤ 2 * Real.exp (4 * K) * ‖Z ω‖ := by
  have hnn := hint.1
  filter_upwards [hgood] with ω hg
  by_cases hz : Z ω = 0
  · simp [Aw, hz]
  have hK1 : Lam lamProc a s ω ≤ K := (Lam_mono hnn hloc ω le_rfl (hst.trans htb)).trans (hg.2 hz)
  have hK2 : Lam lamProc s t ω ≤ K := (Lam_mono hnn hloc ω has htb).trans (hg.2 hz)
  have h1 := norm_Vf_le N hnn u a s ω
  have h2 := norm_exp_neg_c_mul_le u (Lam_nonneg hnn s t ω)
  have h3 : Real.exp (2 * Lam lamProc a s ω) ≤ Real.exp (2 * K) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (2 * Lam lamProc s t ω) ≤ Real.exp (2 * K) := Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp (4 * K) = Real.exp (2 * K) * Real.exp (2 * K) := by
    rw [← Real.exp_add]; ring_nf
  unfold Aw
  rw [norm_mul, norm_mul, norm_mul, e4]
  have hc := norm_c_le u
  unfold cc
  calc ‖Complex.exp (Complex.I * ↑u) - 1‖ * ‖Z ω‖ * ‖Vf N lamProc u a s ω‖ *
        ‖Complex.exp (-(Complex.exp (Complex.I * ↑u) - 1) * ↑(Lam lamProc s t ω))‖
      ≤ 2 * ‖Z ω‖ * Real.exp (2 * K) * Real.exp (2 * K) := by
        gcongr
        · exact h1.trans h3
        · exact h2.trans h4
    _ = _ := by ring

include hint hjoint hGH hGm hloc hNH hZ hgood hK in
lemma integral_D {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    Integrable (fun ω => Aw N lamProc u a Z s t ω * ((nR N ω s t : ℂ) - Lam lamProc s t ω)) P ∧
    ∫ ω, Aw N lamProc u a Z s t ω * ((nR N ω s t : ℂ) - Lam lamProc s t ω) ∂P = 0 := by
  have hnn := hint.1
  have hA := aesm_Aw (P := P) (N := N) (H := H) (hGH := hGH) (hNH := hNH) (hjoint := hjoint) (hGm := hGm) (hloc := hloc) (hint := hint) (u := u) (a := a) (Z := Z) (hZ := hZ) (t := t) has
  have hAm : AEStronglyMeasurable (Aw N lamProc u a Z s t) P := aesm_mono (H.le_top s) hA
  have hb := norm_Aw_le (P := P) (N := N) (H := H) (hloc := hloc) (hint := hint) (u := u) (a := a) (b := b) (Z := Z) (K := K) (hgood := hgood) has hst htb
  have i1 : Integrable (fun ω => nR N ω s t • Aw N lamProc u a Z s t ω) P := by
    refine ((integrable_Z_nR (P := P) (N := N) (H := H) (hjoint := hjoint) (hloc := hloc) (hint := hint) (a := a) (b := b) (Z := Z) (hZ := hZ) (K := K) (hgood := hgood) has hst htb).const_mul
      (2 * Real.exp (4 * K))).mono' ((measurable_nR N s t).aestronglyMeasurable.smul hAm) ?_
    filter_upwards [hb] with ω hω
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (nR_nonneg _ _ _ _)]
    nlinarith [nR_nonneg N ω s t, norm_nonneg (Aw N lamProc u a Z s t ω)]
  have i2 : Integrable (fun ω => Lam lamProc s t ω • Aw N lamProc u a Z s t ω) P := by
    refine ((integrable_Z_Lam (P := P) (N := N) (H := H) (hjoint := hjoint) (hloc := hloc) (hint := hint) (a := a) (b := b) (Z := Z) (hZ := hZ) (K := K) (hK := hK) (hgood := hgood) has htb).const_mul
      (2 * Real.exp (4 * K))).mono'
      ((stronglyMeasurable_Lam hjoint s t).aestronglyMeasurable.smul hAm) ?_
    filter_upwards [hb] with ω hω
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Lam_nonneg hnn _ _ _)]
    nlinarith [Lam_nonneg hnn s t ω, norm_nonneg (Aw N lamProc u a Z s t ω)]
  have e : (fun ω => Aw N lamProc u a Z s t ω * ((nR N ω s t : ℂ) - Lam lamProc s t ω)) =
      fun ω => nR N ω s t • Aw N lamProc u a Z s t ω - Lam lamProc s t ω • Aw N lamProc u a Z s t ω := by
    funext ω; simp only [Complex.real_smul]; ring
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, sub_eq_zero]
  obtain ⟨A', hA'm, hAA'⟩ := hA
  have k1 : ∫ ω, nR N ω s t • Aw N lamProc u a Z s t ω ∂P = ∫ ω, nR N ω s t • A' ω ∂P :=
    integral_congr_ae (hAA'.mono fun ω h => by simp only [h])
  have k2 : ∫ ω, Lam lamProc s t ω • Aw N lamProc u a Z s t ω ∂P =
      ∫ ω, Lam lamProc s t ω • A' ω ∂P :=
    integral_congr_ae (hAA'.mono fun ω h => by simp only [h])
  rw [k1, k2]
  exact integral_smul_count_eq P N H lamProc hint hjoint hnn hst A' hA'm

end core

end WatanabeAux

-- ===== part 6 =====

namespace WatanabeAux
open MeasureTheory Filter Topology PalmQueueing.Palm
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

variable {Ω : Type*}

section pw
variable [MeasurableSpace Ω]

lemma sum_cells_nR (N : PointProcess Ω) (ω : Ω) (a b : ℝ) (hab : a ≤ b) (m : ℕ) :
    ∑ k ∈ Finset.range m, nR N ω (grid a b m k) (grid a b m (k+1)) = nR N ω a (grid a b m m) := by
  have : ∀ k, nR N ω (grid a b m k) (grid a b m (k+1)) =
      nR N ω a (grid a b m (k+1)) - nR N ω a (grid a b m k) := by
    intro k; rw [nR_add N ω (grid_ge a b hab m k) (grid_le_succ a b hab m k)]; ring
  simp_rw [this]; rw [Finset.sum_range_sub (fun k => nR N ω a (grid a b m k)), grid_zero, nR_self, sub_zero]

lemma nR_le_of_le (N : PointProcess Ω) (ω : Ω) {a t b : ℝ} (h : t ≤ b) :
    nR N ω a t ≤ nR N ω a b :=
  ENNReal.toReal_mono (count_Ioc_ne_top _ _ _ _) (measure_mono (Set.Ioc_subset_Ioc_right h))

lemma sum_cells_Lam {lamProc : ℝ → Ω → ℝ}
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (ω : Ω) (a b : ℝ) (hab : a ≤ b) (m : ℕ) :
    ∑ k ∈ Finset.range m, Lam lamProc (grid a b m k) (grid a b m (k+1)) ω =
      Lam lamProc a (grid a b m m) ω := by
  have : ∀ k, Lam lamProc (grid a b m k) (grid a b m (k+1)) ω =
      Lam lamProc a (grid a b m (k+1)) ω - Lam lamProc a (grid a b m k) ω := by
    intro k; rw [Lam_add hloc ω (grid_ge a b hab m k) (grid_le_succ a b hab m k)]; ring
  simp_rw [this]; rw [Finset.sum_range_sub (fun k => Lam lamProc a (grid a b m k) ω), grid_zero, Lam_self, sub_zero]

/-- the remainder -/
noncomputable def Rm (N : PointProcess Ω) (lamProc : ℝ → Ω → ℝ) (u a b : ℝ) (Z : Ω → ℂ)
    (m : ℕ) (ω : Ω) : ℂ :=
  ∑ k ∈ Finset.range m, Z ω * Vf N lamProc u a (grid a b m k) ω *
    (jerr u (nR N ω (grid a b m k) (grid a b m (k+1))) *
        Complex.exp (-(cc u) * Lam lamProc (grid a b m k) (grid a b m (k+1)) ω) +
      derr u (Lam lamProc (grid a b m k) (grid a b m (k+1)) ω))

lemma telescope (N : PointProcess Ω) {lamProc : ℝ → Ω → ℝ}
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (u a b : ℝ) (hab : a ≤ b) (Z : Ω → ℂ) (ω : Ω) {m : ℕ} (hm : m ≠ 0) :
    Z ω * (Vf N lamProc u a b ω - 1) =
      ∑ k ∈ Finset.range m, Aw N lamProc u a Z (grid a b m k) (grid a b m (k+1)) ω *
          ((nR N ω (grid a b m k) (grid a b m (k+1)) : ℂ) -
            Lam lamProc (grid a b m k) (grid a b m (k+1)) ω) +
        Rm N lamProc u a b Z m ω := by
  have h1 : Vf N lamProc u a b ω - 1 = ∑ k ∈ Finset.range m,
      (Vf N lamProc u a (grid a b m (k+1)) ω - Vf N lamProc u a (grid a b m k) ω) := by
    rw [Finset.sum_range_sub (fun k => Vf N lamProc u a (grid a b m k) ω), grid_last a b hm, grid_zero, Vf_self]
  rw [h1, Finset.mul_sum, Rm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Vf_step N hloc u ω (grid_ge a b hab m k) (grid_le_succ a b hab m k)]
  have := step_identity u (nR N ω (grid a b m k) (grid a b m (k+1)))
    (Lam lamProc (grid a b m k) (grid a b m (k+1)) ω)
  unfold Aw
  linear_combination (Z ω * Vf N lamProc u a (grid a b m k) ω) * this

lemma jerr_bound (u : ℝ) {x : ℝ} (hx : 0 ≤ x) : ‖jerr u x‖ ≤ (|u| + 2) * x := by
  unfold jerr cc; exact jump_err_bound u hx

lemma derr_bound (u : ℝ) {x K : ℝ} (hx : 0 ≤ x) (hxK : x ≤ K) :
    ‖derr u x‖ ≤ (4 * Real.exp (2 * K) + 4) * x := by
  unfold derr cc; exact drift_err_bound u hx hxK

lemma derr_small (u : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1/2) : ‖derr u x‖ ≤ 12 * x ^ 2 := by
  unfold derr cc; exact drift_err_small u hx hx2

lemma norm_Rm_le (N : PointProcess Ω) {lamProc : ℝ → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ lamProc t ω)
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (u a b : ℝ) (hab : a ≤ b) (Z : Ω → ℂ) (K : ℝ) (hK : 0 ≤ K) (ω : Ω)
    (hg : ‖Z ω‖ ≤ 1 ∧ (Z ω ≠ 0 → Lam lamProc a b ω ≤ K)) (m : ℕ) :
    ‖Rm N lamProc u a b Z m ω‖ ≤ Real.exp (4 * K) * (|u| + 2) * (‖Z ω‖ * nR N ω a b) +
      Real.exp (2 * K) * (4 * Real.exp (2 * K) + 4) * K := by
  have hpos : 0 ≤ Real.exp (4 * K) * (|u| + 2) * (‖Z ω‖ * nR N ω a b) +
      Real.exp (2 * K) * (4 * Real.exp (2 * K) + 4) * K := by
    have := nR_nonneg N ω a b
    positivity
  by_cases hz : Z ω = 0
  · simp only [Rm, hz, zero_mul, Finset.sum_const_zero, norm_zero]; rw [hz] at hpos; simpa using hpos
  have hLab := hg.2 hz
  set C := 4 * Real.exp (2 * K) + 4 with hC
  have e4 : Real.exp (4 * K) = Real.exp (2 * K) * Real.exp (2 * K) := by
    rw [← Real.exp_add]; ring_nf
  have term : ∀ k ∈ Finset.range m,
      ‖Z ω * Vf N lamProc u a (grid a b m k) ω *
        (jerr u (nR N ω (grid a b m k) (grid a b m (k+1))) *
          Complex.exp (-(cc u) * Lam lamProc (grid a b m k) (grid a b m (k+1)) ω) +
        derr u (Lam lamProc (grid a b m k) (grid a b m (k+1)) ω))‖ ≤
      Real.exp (4 * K) * (|u| + 2) * ‖Z ω‖ * nR N ω (grid a b m k) (grid a b m (k+1)) +
        Real.exp (2 * K) * C * Lam lamProc (grid a b m k) (grid a b m (k+1)) ω := by
    intro k hk
    have hk' : k + 1 ≤ m := Finset.mem_range.1 hk
    set t0 := grid a b m k
    set t1 := grid a b m (k+1)
    have ht0 : a ≤ t0 := grid_ge a b hab m k
    have ht01 : t0 ≤ t1 := grid_le_succ a b hab m k
    have ht1 : t1 ≤ b := grid_le a b hab m (k+1) hk'
    set dn := nR N ω t0 t1
    set dL := Lam lamProc t0 t1 ω
    have hdn : 0 ≤ dn := nR_nonneg _ _ _ _
    have hdL : 0 ≤ dL := Lam_nonneg hnn _ _ _
    have hdLK : dL ≤ K := (Lam_mono hnn hloc ω ht0 ht1).trans hLab
    have hL0K : Lam lamProc a t0 ω ≤ K := (Lam_mono hnn hloc ω le_rfl (ht01.trans ht1)).trans hLab
    have hV : ‖Vf N lamProc u a t0 ω‖ ≤ Real.exp (2 * K) :=
      (norm_Vf_le N hnn u a t0 ω).trans (Real.exp_le_exp.2 (by linarith))
    have hE : ‖Complex.exp (-(cc u) * dL)‖ ≤ Real.exp (2 * K) := by
      unfold cc
      exact (norm_exp_neg_c_mul_le u hdL).trans (Real.exp_le_exp.2 (by linarith))
    have hj := jerr_bound u hdn
    have hd := derr_bound u hdL hdLK
    have hZ1 := hg.1
    have hZ0 := norm_nonneg (Z ω)
    have hE0 := Real.exp_pos (2 * K)
    calc _ = ‖Z ω‖ * ‖Vf N lamProc u a t0 ω‖ *
          ‖jerr u dn * Complex.exp (-(cc u) * dL) + derr u dL‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖Z ω‖ * Real.exp (2 * K) *
          (‖jerr u dn‖ * ‖Complex.exp (-(cc u) * dL)‖ + ‖derr u dL‖) := by
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ ‖Z ω‖ * Real.exp (2 * K) * ((|u| + 2) * dn * Real.exp (2 * K) + C * dL) := by
          gcongr
      _ = Real.exp (4 * K) * (|u| + 2) * ‖Z ω‖ * dn + ‖Z ω‖ * (Real.exp (2 * K) * C * dL) := by
          rw [e4]; ring
      _ ≤ Real.exp (4 * K) * (|u| + 2) * ‖Z ω‖ * dn + 1 * (Real.exp (2 * K) * C * dL) := by
          gcongr
      _ = _ := by ring
  calc ‖Rm N lamProc u a b Z m ω‖ ≤ ∑ k ∈ Finset.range m,
        (Real.exp (4 * K) * (|u| + 2) * ‖Z ω‖ * nR N ω (grid a b m k) (grid a b m (k+1)) +
          Real.exp (2 * K) * C * Lam lamProc (grid a b m k) (grid a b m (k+1)) ω) :=
        norm_sum_le_of_le _ term
    _ = Real.exp (4 * K) * (|u| + 2) * ‖Z ω‖ * nR N ω a (grid a b m m) +
          Real.exp (2 * K) * C * Lam lamProc a (grid a b m m) ω := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_cells_nR N ω a b hab,
          sum_cells_Lam hloc ω a b hab]
    _ ≤ Real.exp (4 * K) * (|u| + 2) * ‖Z ω‖ * nR N ω a b + Real.exp (2 * K) * C * K := by
        gcongr
        · exact nR_le_of_le N ω (grid_le_last a b hab m)
        · exact (Lam_mono hnn hloc ω le_rfl (grid_le_last a b hab m)).trans hLab
    _ = _ := by ring

end pw

end WatanabeAux

-- ===== part 7 =====

namespace WatanabeAux
open MeasureTheory Filter Topology PalmQueueing.Palm
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

variable {Ω : Type*}

section pw
variable [MeasurableSpace Ω]

lemma jerr_cell (N : PointProcess Ω) (ω : Ω) (u x y : ℝ)
    (h : N.count ω (Set.Ioc x y) = 0 ∨ N.count ω (Set.Ioc x y) = 1) :
    jerr u (nR N ω x y) = 0 := by
  unfold jerr cc nR
  rcases h with h | h <;> simp [h]

lemma tendsto_Rm (N : PointProcess Ω) {lamProc : ℝ → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ lamProc t ω)
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (u a b : ℝ) (hab : a ≤ b) (Z : Ω → ℂ) (ω : Ω) :
    Tendsto (fun m => Rm N lamProc u a b Z m ω) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Lab := Lam lamProc a b ω
  have hLab : 0 ≤ Lab := Lam_nonneg hnn a b ω
  set C := ‖Z ω‖ * Real.exp (2 * Lab) * 12 * Lab with hCdef
  have hC : 0 ≤ C := by positivity
  set η := min (1/2) (ε / (2 * (C + 1))) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨δ1, hδ1, hcell⟩ := count_cell_zero_or_one N ω a b
  obtain ⟨δ2, hδ2, hlam⟩ := Lam_cells_small hloc ω a b hab η hη
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨M0, fun m hm => ?_⟩
  have hba : 0 ≤ (b - a) / δ := div_nonneg (by linarith) hδ.le
  have hmR : (M0 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have hmesh : (b - a) / m < δ := by
    rw [div_lt_iff₀ hmpos]
    rw [div_lt_iff₀ hδ] at hM0
    nlinarith
  rw [dist_zero_right]
  have term : ∀ k ∈ Finset.range m,
      ‖Z ω * Vf N lamProc u a (grid a b m k) ω *
        (jerr u (nR N ω (grid a b m k) (grid a b m (k+1))) *
          Complex.exp (-(cc u) * Lam lamProc (grid a b m k) (grid a b m (k+1)) ω) +
        derr u (Lam lamProc (grid a b m k) (grid a b m (k+1)) ω))‖ ≤
      ‖Z ω‖ * Real.exp (2 * Lab) * 12 * η * Lam lamProc (grid a b m k) (grid a b m (k+1)) ω := by
    intro k hk
    have hk' : k + 1 ≤ m := Finset.mem_range.1 hk
    set t0 := grid a b m k
    set t1 := grid a b m (k+1)
    have ht0 : a ≤ t0 := grid_ge a b hab m k
    have ht01 : t0 ≤ t1 := grid_le_succ a b hab m k
    have ht1 : t1 ≤ b := grid_le a b hab m (k+1) hk'
    have hcellw : t1 - t0 = (b - a) / m := grid_succ_sub a b m k
    have hj : jerr u (nR N ω t0 t1) = 0 :=
      jerr_cell N ω u t0 t1 (hcell t0 t1 ht0 ht1 (by rw [hcellw]; exact hmesh.trans_le (min_le_left _ _)))
    set dL := Lam lamProc t0 t1 ω
    have hdL : 0 ≤ dL := Lam_nonneg hnn _ _ _
    have hdLη : dL < η := hlam t0 t1 ht0 ht01 ht1 (by rw [hcellw]; exact hmesh.trans_le (min_le_right _ _))
    have hd : ‖derr u dL‖ ≤ 12 * η * dL := by
      have := derr_small u hdL (hdLη.le.trans (min_le_left _ _))
      nlinarith
    have hV : ‖Vf N lamProc u a t0 ω‖ ≤ Real.exp (2 * Lab) :=
      (norm_Vf_le N hnn u a t0 ω).trans (Real.exp_le_exp.2 (by
        linarith [Lam_mono hnn hloc ω le_rfl (ht01.trans ht1) (lamProc := lamProc) (a := a) (b := b)]))
    rw [hj, zero_mul, zero_add, norm_mul, norm_mul]
    calc ‖Z ω‖ * ‖Vf N lamProc u a t0 ω‖ * ‖derr u dL‖ ≤
        ‖Z ω‖ * Real.exp (2 * Lab) * (12 * η * dL) := by gcongr
      _ = _ := by ring
  calc ‖Rm N lamProc u a b Z m ω‖ ≤ ∑ k ∈ Finset.range m,
        ‖Z ω‖ * Real.exp (2 * Lab) * 12 * η * Lam lamProc (grid a b m k) (grid a b m (k+1)) ω :=
        norm_sum_le_of_le _ term
    _ = ‖Z ω‖ * Real.exp (2 * Lab) * 12 * η * Lam lamProc a (grid a b m m) ω := by
        rw [← Finset.mul_sum, sum_cells_Lam hloc ω a b hab]
    _ ≤ ‖Z ω‖ * Real.exp (2 * Lab) * 12 * η * Lab := by
        gcongr
        exact Lam_mono hnn hloc ω le_rfl (grid_le_last a b hab m)
    _ = C * η := by rw [hCdef]; ring
    _ ≤ C * (ε / (2 * (C + 1))) := by gcongr; exact min_le_right _ _
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end pw

section core
variable {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (N : PointProcess Ω) (H : History Ω)
  {lamProc : ℝ → Ω → ℝ}
  (hGH : ∀ t, G ≤ H.F t)
  (hNH : ∀ s t, Measurable[H.F t] fun ω => N.count ω (Set.Ioc s t))
  (hjoint : Measurable fun p : ℝ × Ω => lamProc p.1 p.2)
  (hGm : ∀ t, Measurable[G] (lamProc t))
  (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
  (hint : HasIntensity H N P lamProc)
  (u a b : ℝ) (hab : a ≤ b)
  (Z : Ω → ℂ) (hZ : AEStronglyMeasurable[H.F a] Z P) (K : ℝ) (hK : 0 ≤ K)
  (hgood : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1 ∧ (Z ω ≠ 0 → Lam lamProc a b ω ≤ K))

lemma measurable_Vf (N : PointProcess Ω) {lamProc : ℝ → Ω → ℝ}
    (hjoint : Measurable fun p : ℝ × Ω => lamProc p.1 p.2) (u a t : ℝ) :
    Measurable (Vf N lamProc u a t) := by
  unfold Vf
  exact ((measurable_const.mul (Complex.measurable_ofReal.comp (measurable_nR N a t))).cexp).mul
    ((measurable_const.mul (Complex.measurable_ofReal.comp
      (stronglyMeasurable_Lam hjoint a t).measurable)).cexp)

include hGH hNH hjoint hGm hloc hint hab hZ hK hgood in
theorem core : ∫ ω, Z ω * Vf N lamProc u a b ω ∂P = ∫ ω, Z ω ∂P := by
  have hnn := hint.1
  have hZm : AEStronglyMeasurable Z P := aesm_mono (H.le_top a) hZ
  have hRm : ∀ m, AEStronglyMeasurable (Rm N lamProc u a b Z m) P := by
    intro m
    unfold Rm
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    refine (hZm.mul (measurable_Vf N hjoint u a _).aestronglyMeasurable).mul ?_
    unfold jerr derr cc
    have h1 := (measurable_nR N (grid a b m k) (grid a b m (k+1)))
    have h2 := (stronglyMeasurable_Lam hjoint (grid a b m k) (grid a b m (k+1))).measurable
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  set Bd : Ω → ℝ := fun ω => Real.exp (4 * K) * (|u| + 2) * (‖Z ω‖ * nR N ω a b) +
      Real.exp (2 * K) * (4 * Real.exp (2 * K) + 4) * K with hBddef
  have hBd : Integrable Bd P :=
    ((integrable_Z_nR (P := P) (N := N) (H := H) (hjoint := hjoint) (hloc := hloc) (hint := hint)
      (a := a) (b := b) (Z := Z) (hZ := hZ) (K := K) (hgood := hgood) le_rfl hab le_rfl).const_mul
      _).add (integrable_const _)
  have hRb : ∀ m, ∀ᵐ ω ∂P, ‖Rm N lamProc u a b Z m ω‖ ≤ Bd ω := fun m =>
    hgood.mono fun ω hg => norm_Rm_le N hnn hloc u a b hab Z K hK ω hg m
  have hRi : ∀ m, Integrable (Rm N lamProc u a b Z m) P := fun m => hBd.mono' (hRm m) (hRb m)
  have hlim : Tendsto (fun m => ∫ ω, Rm N lamProc u a b Z m ω ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence Bd hRm hBd hRb
      (Eventually.of_forall fun ω => tendsto_Rm N hnn hloc u a b hab Z ω)
    simpa using this
  have hD : ∀ m ≠ 0, ∫ ω, Z ω * (Vf N lamProc u a b ω - 1) ∂P =
      ∫ ω, Rm N lamProc u a b Z m ω ∂P := by
    intro m hm
    have hDi : ∀ k ∈ Finset.range m,
        Integrable (fun ω => Aw N lamProc u a Z (grid a b m k) (grid a b m (k+1)) ω *
          ((nR N ω (grid a b m k) (grid a b m (k+1)) : ℂ) -
            Lam lamProc (grid a b m k) (grid a b m (k+1)) ω)) P ∧
        ∫ ω, Aw N lamProc u a Z (grid a b m k) (grid a b m (k+1)) ω *
          ((nR N ω (grid a b m k) (grid a b m (k+1)) : ℂ) -
            Lam lamProc (grid a b m k) (grid a b m (k+1)) ω) ∂P = 0 := fun k hk =>
      integral_D (P := P) (N := N) (H := H) (hGH := hGH) (hNH := hNH) (hjoint := hjoint)
        (hGm := hGm) (hloc := hloc) (hint := hint) (u := u) (a := a) (b := b) (Z := Z) (hZ := hZ)
        (K := K) (hK := hK) (hgood := hgood) (grid_ge a b hab m k) (grid_le_succ a b hab m k)
        (grid_le a b hab m (k+1) (Finset.mem_range.1 hk))
    rw [integral_congr_ae (Eventually.of_forall fun ω => telescope N hloc u a b hab Z ω hm)]
    rw [integral_add (integrable_finset_sum _ fun k hk => (hDi k hk).1) (hRi m),
      integral_finset_sum _ fun k hk => (hDi k hk).1, Finset.sum_eq_zero fun k hk => (hDi k hk).2,
      zero_add]
  have h0 : ∫ ω, Z ω * (Vf N lamProc u a b ω - 1) ∂P = 0 := by
    refine tendsto_nhds_unique ?_ hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact hD m (by omega)
  have hZV : Integrable (fun ω => Z ω * Vf N lamProc u a b ω) P := by
    refine Integrable.of_bound (hZm.mul (measurable_Vf N hjoint u a b).aestronglyMeasurable)
      (Real.exp (2 * K)) ?_
    filter_upwards [hgood] with ω hg
    rw [norm_mul]
    by_cases hz : Z ω = 0
    · simp [hz, (Real.exp_pos _).le]
    · calc ‖Z ω‖ * ‖Vf N lamProc u a b ω‖ ≤ 1 * Real.exp (2 * K) := by
            apply mul_le_mul hg.1 ((norm_Vf_le N hnn u a b ω).trans
              (Real.exp_le_exp.2 (by linarith [hg.2 hz]))) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  have hZi : Integrable Z P := Integrable.of_bound hZm 1 (hgood.mono fun ω h => h.1)
  have e : ∫ ω, Z ω * (Vf N lamProc u a b ω - 1) ∂P =
      ∫ ω, Z ω * Vf N lamProc u a b ω ∂P - ∫ ω, Z ω ∂P := by
    rw [← integral_sub hZV hZi]; congr 1; funext ω; ring
  rw [e] at h0
  exact sub_eq_zero.1 h0

end core

end WatanabeAux

-- ===== part 8 =====

open MeasureTheory Filter Topology
open PalmQueueing.Palm WatanabeAux

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : PointProcess Ω) (Gh : History Ω) (hGconst : ∀ s t : ℝ, Gh.F s = Gh.F t)
    (HN H : History Ω)
    (hHN : ∀ (t : ℝ) (C : Set ℝ), MeasurableSet C → C ⊆ Set.Iic t →
      Measurable[HN.F t] fun ω => N.count ω C)
    (hform : ∀ t : ℝ, H.F t = HN.F t ⊔ Gh.F t)
    (lamProc : ℝ → Ω → ℝ)
    (hjoint : Measurable fun p : ℝ × Ω => lamProc p.1 p.2)
    (hGmeas : ∀ t : ℝ, Measurable[Gh.F 0] (lamProc t))
    (hloc : ∀ (a b : ℝ) (ω : Ω), IntegrableOn (fun t => lamProc t ω) (Set.Ioc a b) volume)
    (hintensity : HasIntensity H N P lamProc)
    (u : ℝ) (a b : ℝ) (hab : a ≤ b) :
    condExp (Gh.F 0 ⊔ HN.F a) P
        (fun ω => Complex.exp (Complex.I * u * ((N.count ω (Set.Ioc a b)).toReal)))
      =ᵐ[P] fun ω => Complex.exp ((Complex.exp (Complex.I * u) - 1) *
        ((∫ t in Set.Ioc a b, lamProc t ω ∂(volume : Measure ℝ) : ℝ) : ℂ)) := by
  have hnn := hintensity.1
  have hGH : ∀ t, Gh.F 0 ≤ H.F t := fun t => by
    rw [hform t, hGconst 0 t]; exact le_sup_right
  have hNH : ∀ s t, Measurable[H.F t] fun ω => N.count ω (Set.Ioc s t) := fun s t =>
    (hHN t (Set.Ioc s t) measurableSet_Ioc Set.Ioc_subset_Iic_self).mono
      (by rw [hform t]; exact le_sup_left) le_rfl
  have hm : Gh.F 0 ⊔ HN.F a = H.F a := by rw [hform a, hGconst a 0, sup_comm]
  have hG : Gh.F 0 ≤ ‹MeasurableSpace Ω› := (hGH 0).trans (H.le_top 0)
  set f : Ω → ℂ := fun ω => Complex.exp (Complex.I * u * ((N.count ω (Set.Ioc a b)).toReal))
    with hfdef
  set g : Ω → ℂ := fun ω => Complex.exp ((Complex.exp (Complex.I * u) - 1) *
    ((Lam lamProc a b ω : ℝ) : ℂ)) with hgdef
  change condExp (Gh.F 0 ⊔ HN.F a) P f =ᵐ[P] g
  have hLa := aesm_Lam hG P hjoint hGmeas hnn hloc a b
  have hgG : AEStronglyMeasurable[Gh.F 0] g P :=
    Complex.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const (b := Complex.exp (Complex.I * u) - 1)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hLa))
  have hgH : AEStronglyMeasurable[H.F a] g P := aesm_mono (hGH a) hgG
  have hgb : ∀ ω, ‖g ω‖ ≤ 1 := fun ω => norm_exp_c_mul_le u (Lam_nonneg hnn a b ω)
  have hfm : Measurable f := by
    have := measurable_nR N a b
    unfold nR at this
    simp only [hfdef]
    fun_prop
  have hfb : ∀ ω, ‖f ω‖ ≤ 1 := fun ω => by
    simp only [hfdef]
    rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
  have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall hfb)
  have hgi : Integrable g P := Integrable.of_bound (aesm_mono (H.le_top a) hgH) 1
    (Eventually.of_forall hgb)
  obtain ⟨Lt, hLtm, hLt⟩ := hLa
  -- the key identity on events of `H.F a`
  have key : ∀ A, MeasurableSet[H.F a] A → ∫ ω in A, g ω ∂P = ∫ ω in A, f ω ∂P := by
    intro A hA
    have hA' : MeasurableSet A := H.le_top a _ hA
    set B : ℕ → Set Ω := fun K => {ω | Lt ω ≤ K} with hBdef
    have hBG : ∀ K, MeasurableSet[Gh.F 0] (B K) := fun K =>
      hLtm.measurable measurableSet_Iic
    have hBH : ∀ K, MeasurableSet[H.F a] (A ∩ B K) := fun K => hA.inter (hGH a _ (hBG K))
    have step : ∀ K : ℕ, ∫ ω in A ∩ B K, g ω ∂P = ∫ ω in A ∩ B K, f ω ∂P := by
      intro K
      set Z : Ω → ℂ := (A ∩ B K).indicator g with hZdef
      have hZ : AEStronglyMeasurable[H.F a] Z P := by
        obtain ⟨g', hg'm, hgg'⟩ := hgH
        refine ⟨(A ∩ B K).indicator g', hg'm.indicator (hBH K), ?_⟩
        exact hgg'.indicator
      have hgood : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 1 ∧ (Z ω ≠ 0 → Lam lamProc a b ω ≤ K) := by
        filter_upwards [hLt] with ω hω
        refine ⟨?_, fun hz => ?_⟩
        · simp only [hZdef, Set.indicator]
          split_ifs
          · exact hgb ω
          · simp
        · have hmem : ω ∈ A ∩ B K := by
            by_contra h; exact hz (Set.indicator_of_notMem h _)
          rw [hω]; exact hmem.2
      have hc := core P N H hGH hNH hjoint hGmeas hloc hintensity u a b hab Z hZ K K.cast_nonneg
        hgood
      have e1 : (fun ω => Z ω * Vf N lamProc u a b ω) = (A ∩ B K).indicator f := by
        funext ω
        simp only [hZdef, Set.indicator]
        split_ifs
        · simp only [hgdef, hfdef, Vf, nR, cc]
          rw [mul_comm (Complex.exp (Complex.I * u * _)), ← mul_assoc, ← Complex.exp_add]
          ring_nf
          simp
        · simp
      rw [e1, integral_indicator ((hA').inter (hG _ (hBG K))),
        integral_indicator ((hA').inter (hG _ (hBG K)))] at hc
      exact hc.symm
    have hunion : (⋃ K, A ∩ B K) = A := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, hBdef, Set.mem_setOf_eq]
      constructor
      · rintro ⟨K, h, _⟩; exact h
      · intro h
        obtain ⟨K, hK⟩ := exists_nat_ge (Lt ω)
        exact ⟨K, h, hK⟩
    have hmono : Monotone fun K => A ∩ B K := by
      intro K K' hKK' ω ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      simp only [hBdef, Set.mem_setOf_eq] at h2 ⊢
      exact h2.trans (by exact_mod_cast hKK')
    have hsm : ∀ K, MeasurableSet (A ∩ B K) := fun K => (hA').inter (hG _ (hBG K))
    have tg := tendsto_setIntegral_of_monotone (f := g) hsm hmono hgi.integrableOn
    have tf := tendsto_setIntegral_of_monotone (f := f) hsm hmono hfi.integrableOn
    rw [hunion] at tg tf
    simp_rw [step] at tg
    exact tendsto_nhds_unique tg tf
  have hm' : Gh.F 0 ⊔ HN.F a ≤ ‹MeasurableSpace Ω› := hm ▸ H.le_top a
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hfi (fun s _ _ => hgi.integrableOn)
    (fun s hs _ => key s (hm ▸ hs)) ?_).symm
  rw [hm]; exact hgH

