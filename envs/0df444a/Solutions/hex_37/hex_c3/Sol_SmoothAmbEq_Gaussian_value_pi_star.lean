-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.value_pi_star
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:25:10.224636+00:00
-- url     : https://prove2.me/submissions/1bd6d301-413d-40f7-8c2c-948619fe2afc

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_1c.hex_2a.Thm_SmoothAmbEq_Gaussian_ito_integral_unique
import Theorems.hex_7e.hex_b3.Thm_SmoothAmbEq_Gaussian_ito_integral_affine
import Theorems.hex_de.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_5_3
import Theorems.hex_5d.hex_fe.Thm_SmoothAmbEq_Gaussian_lemma_C_3_affine
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium
import Theorems.hex_ce.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_C_2


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace PiI

open SmoothAmbEq.Gaussian


/-! ## General tools -/

section Tools

/-- Left-endpoint Riemann sums of a continuous function converge to its integral. -/
lemma riemann (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
      (b - a) / (n + 1) * f (a + i * ((b - a) / (n + 1)))) atTop (𝓝 (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 < b - a := by linarith
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn => ?_⟩
  set k := (b - a) / (n + 1) with hk
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hk0 : 0 < k := by positivity
  have hkδ : k < δ := by
    rw [hk, div_lt_iff₀ hn1]
    rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  set x : ℕ → ℝ := fun i => a + i * k with hx
  have hxmem : ∀ i, i ≤ n + 1 → x i ∈ Icc a b := by
    intro i hi
    have hi' : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
    constructor
    · simp only [hx]; have : (0:ℝ) ≤ i * k := by positivity
      linarith
    · simp only [hx]
      have : (i : ℝ) * k ≤ (n + 1) * k := mul_le_mul_of_nonneg_right hi' hk0.le
      have h2 : (n + 1 : ℝ) * k = b - a := by rw [hk]; field_simp
      linarith
  have hxsucc : ∀ i : ℕ, x (i + 1) = x i + k := by
    intro i; simp only [hx]; push_cast; ring
  have hxlast : x (n + 1) = b := by
    simp only [hx]; push_cast; rw [hk]; field_simp; ring
  have hsub : ∀ i, i < n + 1 → uIcc (x i) (x (i + 1)) ⊆ Icc a b := by
    intro i hi
    rw [uIcc_of_le (by rw [hxsucc]; linarith)]
    exact Icc_subset_Icc (hxmem i hi.le).1 (hxmem (i + 1) hi).2
  have hint : ∀ i < n + 1, IntervalIntegrable f MeasureTheory.volume (x i) (x (i + 1)) :=
    fun i hi => (hf.mono (hsub i hi)).intervalIntegrable
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hx0 : x 0 = a := by simp [hx]
  rw [hx0, hxlast] at hsum
  rw [← hsum, dist_eq_norm, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ‖k * f (a + i * k) - ∫ u in x i..x (i + 1), f u‖ ≤ ε / (2 * (b - a)) * k := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hconst : k * f (a + i * k) = ∫ _ in x i..x (i + 1), f (x i) := by
      rw [intervalIntegral.integral_const, hxsucc]; simp [hx, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint i hi)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x i) (b := x (i + 1))
      (C := ε / (2 * (b - a))) (f := fun u => f (x i) - f u) ?_
    · rw [hxsucc, add_sub_cancel_left, abs_of_pos hk0] at this
      rw [hxsucc]; exact this
    · intro u hu
      rw [uIoc_of_le (by rw [hxsucc]; linarith)] at hu
      rw [hxsucc] at hu
      have hu' : u ∈ Icc a b := hsub i hi (by
        rw [uIcc_of_le (by rw [hxsucc]; linarith), hxsucc]; exact ⟨hu.1.le, hu.2⟩)
      have := hδf (x i) (hxmem i hi.le) u hu' (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
      rw [Real.dist_eq] at this
      exact this.le
  calc ‖∑ i ∈ Finset.range (n + 1), (k * f (a + i * k) - ∫ u in x i..x (i + 1), f u)‖
      ≤ ∑ i ∈ Finset.range (n + 1), ‖k * f (a + i * k) - ∫ u in x i..x (i + 1), f u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), ε / (2 * (b - a)) * k := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hk]; push_cast; field_simp
    _ < ε := by linarith

/-- An a.e. limit of a.e.-strongly measurable functions (w.r.t. a sub-σ-algebra `m`, not
necessarily contained in the ambient one) is a.e.-strongly measurable w.r.t. `m`. -/
lemma aesm_lim {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable[m] (f n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    AEStronglyMeasurable[m] g P := by
  classical
  set G : ℕ → Ω → ℝ := fun n => (hf n).mk (f n) with hG
  have hGm : ∀ n, Measurable[m] (G n) := fun n => (hf n).stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (g ω)) := by
    have : ∀ᵐ ω ∂P, ∀ n, f n ω = G n ω := ae_all_iff.2 fun n => (hf n).ae_eq_mk
    filter_upwards [this, hlim] with ω h1 h2
    have : (fun n => G n ω) = fun n => f n ω := funext fun n => (h1 n).symm
    rw [this]; exact h2
  set S : Set Ω := {ω | ∃ l, Tendsto (fun n => G n ω) atTop (𝓝 l)} with hSdef
  have hS : MeasurableSet[m] S := measurableSet_exists_tendsto hGm
  set L : Ω → ℝ := fun ω => if ω ∈ S then limUnder atTop (fun n => G n ω) else 0 with hLdef
  set H : ℕ → Ω → ℝ := fun n ω => if ω ∈ S then G n ω else 0 with hHdef
  have hHm : ∀ n, Measurable[m] (H n) := fun n => Measurable.ite hS (hGm n) measurable_const
  have hHL : Tendsto H atTop (𝓝 L) := by
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [hHdef, hLdef, if_pos hω]
      exact tendsto_nhds_limUnder hω
    · simp only [hHdef, hLdef, if_neg hω]
      exact tendsto_const_nhds
  have hL : Measurable[m] L := measurable_of_tendsto_metrizable hHm hHL
  refine ⟨L, hL.stronglyMeasurable, ?_⟩
  filter_upwards [hae] with ω hω
  have hω' : ω ∈ S := ⟨_, hω⟩
  simp only [hLdef, if_pos hω']
  exact tendsto_nhds_unique hω (tendsto_nhds_limUnder hω')

lemma aesm_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) P) :
    AEStronglyMeasurable[m] (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Time integrals of a.e.-continuous processes are measurable w.r.t. any σ-algebra to which
the process is adapted (Riemann sums). -/
lemma integral_aesm {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    (F : ℝ → Ω → ℝ) {c d : ℝ} (hcd : c ≤ d)
    (hF : ∀ u ∈ Icc c d, AEStronglyMeasurable[m] (F u) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun u => F u ω) (Icc c d)) :
    AEStronglyMeasurable[m] (fun ω => ∫ u in c..d, F u ω) P := by
  rcases hcd.eq_or_lt with h | h
  · subst h
    simp only [intervalIntegral.integral_same]
    exact aestronglyMeasurable_const
  refine aesm_lim m P (fun (n : ℕ) ω => ∑ i ∈ Finset.range (n + 1),
      (d - c) / (n + 1) * F (c + i * ((d - c) / (n + 1))) ω) _ (fun n => ?_) ?_
  · refine aesm_sum m P _ (fun (i : ℕ) ω => (d - c) / (n + 1) * F (c + i * ((d - c) / (n + 1))) ω)
      fun i hi => ?_
    refine (hF _ ⟨?_, ?_⟩).const_mul _
    · have : (0 : ℝ) ≤ i * ((d - c) / (n + 1)) := by
        have : 0 ≤ d - c := by linarith
        positivity
      linarith
    · have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hn : (0 : ℝ) < n + 1 := by positivity
      have : (i : ℝ) * ((d - c) / (n + 1)) ≤ d - c := by
        rw [mul_div_assoc', div_le_iff₀ hn]
        nlinarith
      linarith
  · filter_upwards [hcont] with ω hω
    exact riemann (fun u => F u ω) h hω


variable {Ω : Type*} [MeasurableSpace Ω]

lemma filt_mono (W : ℝ≥0 → Ω → ℝ) (t : ℝ) {v w : ℝ≥0} (h : v ≤ w) :
    shiftFiltration W t v ≤ shiftFiltration W t w := by
  unfold shiftFiltration
  exact iSup₂_le fun u hu => le_iSup₂ (f := fun u (_ : u ≤ w) =>
    MeasurableSpace.comap (shiftBM W t u) (by infer_instance)) u (hu.trans h)

lemma shiftBM_meas (W : ℝ≥0 → Ω → ℝ) (t : ℝ) {u v : ℝ≥0} (h : u ≤ v) :
    Measurable[shiftFiltration W t v] (shiftBM W t u) := by
  apply Measurable.of_comap_le
  unfold shiftFiltration
  exact le_iSup₂ (f := fun u (_ : u ≤ v) =>
    MeasurableSpace.comap (shiftBM W t u) (by infer_instance)) u h


end Tools

lemma ftc_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u => ∫ s in a..u, f s) (f t) (Icc a b) t := by
  set g : ℝ → ℝ := fun s => f (max a (min s b)) with hg_def
  have hgc : Continuous g := by
    apply hf.comp_continuous (by fun_prop)
    intro s; exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hgf : EqOn g f (Icc a b) := by
    intro s hs; simp [hg_def, min_eq_left hs.2, max_eq_right hs.1]
  have hd : HasDerivAt (fun u => ∫ s in a..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  rw [← hgf ht]
  refine hd.hasDerivWithinAt.congr_of_mem ?_ ht
  intro u hu
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hu.1] at hs
  exact (hgf ⟨hs.1, hs.2.trans hu.2⟩).symm

/-- Uniqueness for the linear integral equation `f(s) = x₀ + ∫_{t₀}^s r f`. -/

lemma lin_unique {f : ℝ → ℝ} {t₀ T x₀ r : ℝ} (hT : t₀ ≤ T) (hf : ContinuousOn f (Icc t₀ T))
    (h : ∀ s ∈ Icc t₀ T, f s = x₀ + ∫ u in t₀..s, r * f u) :
    ∀ s ∈ Icc t₀ T, f s = x₀ * Real.exp (r * (s - t₀)) := by
  set F : ℝ → ℝ := fun s => ∫ u in t₀..s, f u with hF
  have hFd : ∀ s ∈ Icc t₀ T, HasDerivWithinAt F (f s) (Icc t₀ T) s :=
    fun s hs => ftc_right hT hf hs
  have hFeq : ∀ s ∈ Icc t₀ T, f s = x₀ + r * F s := by
    intro s hs
    rw [h s hs, hF, intervalIntegral.integral_const_mul]
  set K : ℝ → ℝ := fun s => Real.exp (-(r * (s - t₀))) * (x₀ + r * F s) with hK
  have hKd : ∀ s ∈ Icc t₀ T, HasDerivWithinAt K 0 (Icc t₀ T) s := by
    intro s hs
    have he : HasDerivAt (fun s => Real.exp (-(r * (s - t₀))))
        (Real.exp (-(r * (s - t₀))) * (-(r * 1))) s := by
      have := ((((hasDerivAt_id' s).sub_const t₀).const_mul r).neg).exp
      simpa using this
    have := he.hasDerivWithinAt.mul (((hFd s hs).const_mul r).const_add x₀)
    refine this.congr_deriv ?_
    rw [hFeq s hs]; ring
  have hKc : ContinuousOn K (Icc t₀ T) := fun s hs => (hKd s hs).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hKc (fun x hx =>
    (hKd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)))
  intro s hs
  have h1 := hconst s hs
  have hK0 : K t₀ = x₀ := by simp [hK, hF]
  rw [hK0] at h1
  simp only [hK] at h1
  rw [hFeq s hs]
  have hpos := Real.exp_pos (r * (s - t₀))
  have : Real.exp (-(r * (s - t₀))) * Real.exp (r * (s - t₀)) = 1 := by
    rw [← Real.exp_add]; simp
  calc x₀ + r * F s = Real.exp (r * (s - t₀)) *
        (Real.exp (-(r * (s - t₀))) * (x₀ + r * F s)) := by
          rw [← mul_assoc, mul_comm (Real.exp _) (Real.exp _), this, one_mul]
    _ = x₀ * Real.exp (r * (s - t₀)) := by rw [h1]; ring



/-! ## C¹ functions on a closed interval -/

/-- `g` is `C¹` on `[a, b]` (one-sided derivatives at the endpoints). -/
def C1On (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ g' : ℝ → ℝ, ContinuousOn g' (Icc a b) ∧ ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s

lemma C1On.cont {g : ℝ → ℝ} {a b : ℝ} (h : C1On g a b) : ContinuousOn g (Icc a b) := by
  obtain ⟨g', -, hd⟩ := h
  exact fun s hs => (hd s hs).continuousWithinAt

lemma c1_const (c a b : ℝ) : C1On (fun _ => c) a b :=
  ⟨fun _ => 0, continuousOn_const, fun _ _ => hasDerivWithinAt_const _ _ _⟩

lemma c1_id (a b : ℝ) : C1On (fun s => s) a b :=
  ⟨fun _ => 1, continuousOn_const, fun s _ => hasDerivWithinAt_id _ _⟩

lemma c1_add {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b) :
    C1On (fun s => f s + g s) a b := by
  obtain ⟨f', hf'c, hf'⟩ := hf
  obtain ⟨g', hg'c, hg'⟩ := hg
  exact ⟨fun s => f' s + g' s, hf'c.add hg'c, fun s hs => (hf' s hs).add (hg' s hs)⟩

lemma c1_sub {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b) :
    C1On (fun s => f s - g s) a b := by
  obtain ⟨f', hf'c, hf'⟩ := hf
  obtain ⟨g', hg'c, hg'⟩ := hg
  exact ⟨fun s => f' s - g' s, hf'c.sub hg'c, fun s hs => (hf' s hs).sub (hg' s hs)⟩

lemma c1_mul {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b) :
    C1On (fun s => f s * g s) a b := by
  have hfc := hf.cont
  have hgc := hg.cont
  obtain ⟨f', hf'c, hf'⟩ := hf
  obtain ⟨g', hg'c, hg'⟩ := hg
  exact ⟨fun s => f' s * g s + f s * g' s, (hf'c.mul hgc).add (hfc.mul hg'c),
    fun s hs => (hf' s hs).mul (hg' s hs)⟩

lemma c1_inv {f : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (h0 : ∀ s ∈ Icc a b, f s ≠ 0) :
    C1On (fun s => (f s)⁻¹) a b := by
  have hfc := hf.cont
  obtain ⟨f', hf'c, hf'⟩ := hf
  exact ⟨fun s => -f' s / f s ^ 2,
    hf'c.neg.div (hfc.pow 2) (fun s hs => pow_ne_zero 2 (h0 s hs)),
    fun s hs => (hf' s hs).inv (h0 s hs)⟩

lemma c1_div {f g : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) (hg : C1On g a b)
    (h0 : ∀ s ∈ Icc a b, g s ≠ 0) : C1On (fun s => f s / g s) a b := by
  simp only [div_eq_mul_inv]
  exact c1_mul hf (c1_inv hg h0)

lemma c1_exp {f : ℝ → ℝ} {a b : ℝ} (hf : C1On f a b) : C1On (fun s => Real.exp (f s)) a b := by
  have hfc := hf.cont
  obtain ⟨f', hf'c, hf'⟩ := hf
  exact ⟨fun s => Real.exp (f s) * f' s,
    (Real.continuous_exp.comp_continuousOn hfc).mul hf'c, fun s hs => (hf' s hs).exp⟩

lemma c1_shift {g : ℝ → ℝ} {a b : ℝ} (hg : C1On g a b) (t a' b' : ℝ) (h1 : a ≤ t + a')
    (h2 : t + b' ≤ b) : C1On (fun v => g (t + v)) a' b' := by
  obtain ⟨g', hg'c, hg'⟩ := hg
  have hmap : MapsTo (fun v => t + v) (Icc a' b') (Icc a b) :=
    fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨fun v => g' (t + v), hg'c.comp (continuousOn_const.add continuousOn_id) hmap,
    fun v hv => ?_⟩
  have := (hg' (t + v) (hmap hv)).comp v ((hasDerivWithinAt_id v (Icc a' b')).const_add t) hmap
  rw [mul_one] at this
  exact this

lemma ftc_icc {g g' : ℝ → ℝ} {a b : ℝ} (hg'c : ContinuousOn g' (Icc a b))
    (hg' : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s) {u : ℝ} (hu : u ∈ Icc a b) :
    ∫ w in a..u, g' w = g u - g a := by
  have hcont : ContinuousOn g (Icc a b) := fun s hs => (hg' s hs).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
    (hcont.mono (Icc_subset_Icc le_rfl hu.2))
  · intro x hx
    have hx' : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_le hu.2⟩
    exact ((hg' x (Ioo_subset_Icc_self hx')).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)).hasDerivWithinAt
  · exact (hg'c.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2)).intervalIntegrable

/-- A `C¹` function on `[a, b]` extends to a globally `C¹` function. -/
lemma c1_extend {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : C1On g a b) :
    ∃ p p' : ℝ → ℝ, (∀ u, HasDerivAt p (p' u) u) ∧ Continuous p' ∧ EqOn p g (Icc a b) := by
  obtain ⟨g', hg'c, hg'⟩ := hg
  set cl : ℝ → ℝ := fun u => max a (min u b) with hcl
  have hclc : Continuous cl := by fun_prop
  have hclm : ∀ u, cl u ∈ Icc a b := fun u => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcli : ∀ u ∈ Icc a b, cl u = u := fun u hu => by
    simp [hcl, min_eq_left hu.2, max_eq_right hu.1]
  have hk : Continuous fun u => g' (cl u) :=
    hg'c.comp_continuous hclc hclm
  refine ⟨fun u => g a + ∫ w in a..u, g' (cl w), fun u => g' (cl u), fun u => ?_, hk, ?_⟩
  · exact (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt).const_add _
  · intro u hu
    simp only
    have : ∫ w in a..u, g' (cl w) = ∫ w in a..u, g' w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le hu.1] at hw
      simp only [hcli w ⟨hw.1, hw.2.trans hu.2⟩]
    rw [this, ftc_icc hg'c hg' hu]
    ring

/-! ## The coefficients of `π*` are `C¹` -/

section Coef

variable (M : Model) (c : Coeffs)

lemma zeta_pos {s : ℝ} (hs : 0 ≤ s) : 0 < M.ζ s := by
  have h1 := M.hσ
  have h2 := M.hσ₀
  have : 0 < M.σ ^ 2 + s * M.σ₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hs (sq_nonneg _))
  unfold Model.ζ
  positivity

lemma c1_zeta : C1On M.ζ 0 M.T := by
  have h : C1On (fun s => M.σ ^ 2 * M.σ₀ ^ 2 / (M.σ ^ 2 + s * M.σ₀ ^ 2)) 0 M.T :=
    c1_div (c1_const _ _ _) (c1_add (c1_const _ _ _) (c1_mul (c1_id _ _) (c1_const _ _ _)))
      (fun s hs => (add_pos_of_pos_of_nonneg (by have := M.hσ; positivity)
        (mul_nonneg hs.1 (sq_nonneg _))).ne')
  exact h

lemma c1_zinv : C1On (fun s => (M.ζ s)⁻¹) 0 M.T :=
  c1_inv (c1_zeta M) (fun _ hs => (zeta_pos M hs.1).ne')

variable {M c}

lemma m_cont (hc : SolvesODE510 M c) : ContinuousOn c.m₁ (Icc 0 M.T) ∧
    ContinuousOn c.m₂ (Icc 0 M.T) ∧ ContinuousOn c.m₃ (Icc 0 M.T) :=
  ⟨fun s hs => (hc.2.1 s hs).continuousWithinAt, fun s hs => (hc.2.2.1 s hs).continuousWithinAt,
    fun s hs => (hc.2.2.2.1 s hs).continuousWithinAt⟩

lemma a1_cont (hc : SolvesODE510 M c) :
    ContinuousOn (fun s => a₁ M s (c.m₂ s) (c.m₃ s)) (Icc 0 M.T) := by
  obtain ⟨-, h2, h3⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  have hzi := (c1_zinv M).cont
  show ContinuousOn (fun s => (1 + M.ζ s * c.m₂ s) * ((M.ζ s)⁻¹ + M.α * c.m₂ s) /
    ((M.ζ s)⁻¹ - M.α * c.m₃ s)) _
  exact ((continuousOn_const.add (hz.mul h2)).mul (hzi.add (continuousOn_const.mul h2))).div
    (hzi.sub (continuousOn_const.mul h3)) (fun s hs => (hc.1 s hs).ne')

lemma c1_m2 (hc : SolvesODE510 M c) : C1On c.m₂ 0 M.T := by
  obtain ⟨-, h2, -⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  exact ⟨_, ((((continuousOn_const.add (hz.mul h2)).mul (a1_cont hc)).add (hz.mul h2)).div_const _),
    hc.2.2.1⟩

lemma c1_m3 (hc : SolvesODE510 M c) : C1On c.m₃ 0 M.T := by
  obtain ⟨-, h2, -⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  exact ⟨_, (((continuousOn_const.mul hz).mul h2).sub ((hz.pow 2).mul (h2.pow 2))).div_const _,
    hc.2.2.2.1⟩

lemma c1_m1 (hc : SolvesODE510 M c) : C1On c.m₁ 0 M.T := by
  obtain ⟨h1, -, -⟩ := m_cont hc
  have hz := (c1_zeta M).cont
  exact ⟨_, (((continuousOn_const.mul hz).mul h1).sub ((a1_cont hc).pow 2)).div_const _,
    hc.2.1⟩

lemma c1_a1 (hc : SolvesODE510 M c) : C1On (fun s => a₁ M s (c.m₂ s) (c.m₃ s)) 0 M.T := by
  have h : C1On (fun s => (1 + M.ζ s * c.m₂ s) * ((M.ζ s)⁻¹ + M.α * c.m₂ s) /
      ((M.ζ s)⁻¹ - M.α * c.m₃ s)) 0 M.T :=
    c1_div (c1_mul (c1_add (c1_const _ _ _) (c1_mul (c1_zeta M) (c1_m2 hc)))
      (c1_add (c1_zinv M) (c1_mul (c1_const _ _ _) (c1_m2 hc))))
      (c1_sub (c1_zinv M) (c1_mul (c1_const _ _ _) (c1_m3 hc))) (fun s hs => (hc.1 s hs).ne')
  exact h

variable (M c)

/-- the feedback coefficient: `π*(s, x, b) = AA(s) (b - r)` -/
noncomputable def AA (s : ℝ) : ℝ :=
  Real.exp (-M.r * (M.T - s)) / (M.k * M.σ ^ 2) * (a₁ M s (c.m₂ s) (c.m₃ s) + M.ζ s * c.m₁ s)

lemma piStar_eq (s x b : ℝ) : piStar M c s x b = AA M c s * (b - M.r) := rfl

variable {M c}

lemma c1_AA (hc : SolvesODE510 M c) : C1On (AA M c) 0 M.T := by
  have hk : M.k * M.σ ^ 2 ≠ 0 := by have := M.hk; have := M.hσ; positivity
  have h : C1On (fun s => Real.exp (-M.r * (M.T - s)) / (M.k * M.σ ^ 2) *
      (a₁ M s (c.m₂ s) (c.m₃ s) + M.ζ s * c.m₁ s)) 0 M.T :=
    c1_mul (c1_div (c1_exp (c1_mul (c1_const _ _ _) (c1_sub (c1_const _ _ _) (c1_id _ _))))
      (c1_const _ _ _) (fun _ _ => hk)) (c1_add (c1_a1 hc) (c1_mul (c1_zeta M) (c1_m1 hc)))
  exact h

variable (M c)

/-- deterministic part of the diffusion integrand, in elapsed time -/
noncomputable def PP (t z β v : ℝ) : ℝ :=
  M.σ * (AA M c (t + v) * (M.ζ (t + v) * (β / M.ζ t + z * ((t + v) - t) / M.σ ^ 2) - M.r))

/-- coefficient of the Brownian increment in the diffusion integrand -/
noncomputable def QQ (t v : ℝ) : ℝ := AA M c (t + v) * M.ζ (t + v)

variable {M c}

lemma c1_PP (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T) (z β : ℝ) :
    C1On (PP M c t z β) 0 (M.T - t) := by
  have hA := c1_shift (c1_AA hc) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hZ := c1_shift (c1_zeta M) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hs : M.σ ^ 2 ≠ 0 := by have := M.hσ; positivity
  exact c1_mul (c1_const _ _ _) (c1_mul hA (c1_sub (c1_mul hZ (c1_add (c1_const _ _ _)
    (c1_div (c1_mul (c1_const _ _ _) (c1_sub (c1_add (c1_const _ _ _) (c1_id _ _))
      (c1_const _ _ _))) (c1_const _ _ _) (fun _ _ => hs)))) (c1_const _ _ _)))

lemma c1_QQ (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    C1On (QQ M c t) 0 (M.T - t) := by
  have hA := c1_shift (c1_AA hc) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  have hZ := c1_shift (c1_zeta M) t 0 (M.T - t) (by linarith [ht.1]) (by linarith)
  exact c1_mul hA hZ

end Coef

/-! ## Paths -/

section Path

variable {Ω : Type*} [MeasurableSpace Ω]

lemma toNN_shift {t : ℝ} (ht : 0 ≤ t) (v : ℝ≥0) : (t + v).toNNReal = t.toNNReal + v := by
  ext
  simp [Real.coe_toNNReal _ (by positivity : 0 ≤ t + v), Real.coe_toNNReal _ ht]

lemma toNN_split {t w : ℝ} (ht : 0 ≤ t) (hw : t ≤ w) :
    w.toNNReal = t.toNNReal + (w - t).toNNReal := by
  ext
  simp [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (sub_nonneg.2 hw),
    Real.coe_toNNReal _ (ht.trans hw)]

lemma W_diff (W : ℝ≥0 → Ω → ℝ) {t w : ℝ} (ht : 0 ≤ t) (hw : t ≤ w) (ω : Ω) :
    W w.toNNReal ω - W t.toNNReal ω = shiftBM W t (w - t).toNNReal ω := by
  unfold shiftBM
  rw [← toNN_split ht hw]

variable (M : Model) (c : Coeffs)

lemma integrand_eq (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (z β x : ℝ) (v : ℝ≥0) (ω : Ω) :
    piStar M c (t + v) x (betaZ M W z t β (t + v) ω) * M.σ =
      PP M c t z β v + QQ M c t v * shiftBM W t v ω := by
  rw [piStar_eq]
  unfold betaZ PP QQ shiftBM
  rw [toNN_shift ht v]
  have := M.hσ.ne'
  field_simp
  ring

variable {M c}

lemma betaZ_cont (W : ℝ≥0 → Ω → ℝ) (z t β : ℝ) (ω : Ω) (hω : Continuous fun s => W s ω) :
    ContinuousOn (fun u => betaZ M W z t β u ω) (Icc 0 M.T) := by
  unfold betaZ
  have hW' : Continuous fun u : ℝ => W u.toNNReal ω := hω.comp continuous_real_toNNReal
  exact (c1_zeta M).cont.mul (Continuous.continuousOn (by fun_prop))

lemma pi_cont (hc : SolvesODE510 M c) (W : ℝ≥0 → Ω → ℝ) (z t β : ℝ) (ω : Ω)
    (hω : Continuous fun s => W s ω) :
    ContinuousOn (fun u => piStar M c u 0 (betaZ M W z t β u ω)) (Icc 0 M.T) := by
  show ContinuousOn (fun u => AA M c u * (betaZ M W z t β u ω - M.r)) _
  exact (c1_AA hc).cont.mul ((betaZ_cont W z t β ω hω).sub continuousOn_const)

lemma betaZ_meas (W : ℝ≥0 → Ω → ℝ) (z t β : ℝ) (ht : 0 ≤ t) {u : ℝ} (hu : t ≤ u)
    {w : ℝ≥0} (hw : (u - t).toNNReal ≤ w) :
    Measurable[shiftFiltration W t w] (fun ω => betaZ M W z t β u ω) := by
  unfold betaZ
  have h : (fun ω => W u.toNNReal ω - W t.toNNReal ω) = shiftBM W t (u - t).toNNReal :=
    funext fun ω => W_diff W ht hu ω
  have hm : Measurable[shiftFiltration W t w] (fun ω => W u.toNNReal ω - W t.toNNReal ω) := by
    rw [h]; exact shiftBM_meas W t hw
  exact measurable_const.mul ((measurable_const.add measurable_const).add (hm.div_const _))

end Path

/-! ## The explicit Itô integral -/

section JR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The explicit Itô integral of `ito_integral_affine`, at real elapsed time `s'`. -/
noncomputable def JR (W : ℝ≥0 → Ω → ℝ) (t τ : ℝ) (p p' q q' : ℝ → ℝ) (s' : ℝ) (ω : Ω) : ℝ :=
  (p (min s' τ) * shiftBM W t (min s' τ).toNNReal ω +
      1 / 2 * q (min s' τ) * shiftBM W t (min s' τ).toNNReal ω ^ 2)
    - ((∫ u in (0 : ℝ)..min s' τ, p' u * shiftBM W t u.toNNReal ω) +
        1 / 2 * ∫ u in (0 : ℝ)..min s' τ, q' u * shiftBM W t u.toNNReal ω ^ 2)
    - 1 / 2 * ∫ u in (0 : ℝ)..min s' τ, q u

lemma bbf_cont (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) (hω : Continuous fun s => W s ω) :
    Continuous fun u : ℝ => shiftBM W t u.toNNReal ω := by
  unfold shiftBM
  exact (hω.comp (continuous_const.add continuous_real_toNNReal)).sub continuous_const

lemma JR_cont (W : ℝ≥0 → Ω → ℝ) (t τ : ℝ) (p p' q q' : ℝ → ℝ) (hp : Continuous p)
    (hp' : Continuous p') (hq : Continuous q) (hq' : Continuous q') (ω : Ω)
    (hω : Continuous fun s => W s ω) : Continuous fun s' => JR W t τ p p' q q' s' ω := by
  have hb := bbf_cont W t ω hω
  have hmin : Continuous fun s' : ℝ => min s' τ := continuous_id.min continuous_const
  have i1 : Continuous fun m => ∫ u in (0 : ℝ)..m, p' u * shiftBM W t u.toNNReal ω :=
    intervalIntegral.continuous_primitive (fun a b => (hp'.mul hb).intervalIntegrable a b) 0
  have i2 : Continuous fun m => ∫ u in (0 : ℝ)..m, q' u * shiftBM W t u.toNNReal ω ^ 2 :=
    intervalIntegral.continuous_primitive (fun a b => (hq'.mul (hb.pow 2)).intervalIntegrable a b) 0
  have i3 : Continuous fun m => ∫ u in (0 : ℝ)..m, q u :=
    intervalIntegral.continuous_primitive (fun a b => hq.intervalIntegrable a b) 0
  unfold JR
  exact (((hp.comp hmin).mul (hb.comp hmin)).add ((continuous_const.mul (hq.comp hmin)).mul
    ((hb.comp hmin).pow 2))).sub ((i1.comp hmin).add (continuous_const.mul (i2.comp hmin)))
    |>.sub (continuous_const.mul (i3.comp hmin))

lemma JR_aesm (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t τ : ℝ)
    (hτ : 0 ≤ τ) (p p' q q' : ℝ → ℝ) (hp' : Continuous p') (hq' : Continuous q') {s' : ℝ}
    (hs' : 0 ≤ s') {w : ℝ≥0} (hw : s'.toNNReal ≤ w) :
    AEStronglyMeasurable[shiftFiltration W t w] (JR W t τ p p' q q' s') P := by
  set m := min s' τ with hm
  have hm0 : 0 ≤ m := le_min hs' hτ
  have hmw : ∀ u ∈ Icc 0 m, u.toNNReal ≤ w := fun u hu =>
    (Real.toNNReal_le_toNNReal (hu.2.trans (min_le_left _ _))).trans hw
  have hB : ∀ u ∈ Icc 0 m, Measurable[shiftFiltration W t w] (shiftBM W t u.toNNReal) :=
    fun u hu => shiftBM_meas W t (hmw u hu)
  have hBm := hB m ⟨hm0, le_rfl⟩
  have hc : ∀ᵐ ω ∂P, Continuous fun u : ℝ => shiftBM W t u.toNNReal ω := by
    filter_upwards [hW.cont] with ω hω
    exact bbf_cont W t ω hω
  have i1 : AEStronglyMeasurable[shiftFiltration W t w]
      (fun ω => ∫ u in (0 : ℝ)..m, p' u * shiftBM W t u.toNNReal ω) P := by
    refine integral_aesm (shiftFiltration W t w) P (fun u ω => p' u * shiftBM W t u.toNNReal ω) hm0
      (fun u hu => ((hB u hu).const_mul _).aestronglyMeasurable) ?_
    filter_upwards [hc] with ω hω
    exact (hp'.mul hω).continuousOn
  have i2 : AEStronglyMeasurable[shiftFiltration W t w]
      (fun ω => ∫ u in (0 : ℝ)..m, q' u * shiftBM W t u.toNNReal ω ^ 2) P := by
    refine integral_aesm (shiftFiltration W t w) P (fun u ω => q' u * shiftBM W t u.toNNReal ω ^ 2) hm0
      (fun u hu => (((hB u hu).pow_const 2).const_mul _).aestronglyMeasurable) ?_
    filter_upwards [hc] with ω hω
    exact (hq'.mul (hω.pow 2)).continuousOn
  have h0 : Measurable[shiftFiltration W t w] (fun ω => p m * shiftBM W t m.toNNReal ω +
      1 / 2 * q m * shiftBM W t m.toNNReal ω ^ 2) :=
    (hBm.const_mul _).add ((hBm.pow_const 2).const_mul _)
  unfold JR
  exact ((h0.aestronglyMeasurable.sub (i1.add (i2.const_mul _))).sub
    aestronglyMeasurable_const)

end JR

/-! ## The wealth process under `π*` -/

section Wealth

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `π*` along the posterior mean (it does not depend on wealth). -/
noncomputable def πp (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β : ℝ) (u : ℝ)
    (ω : Ω) : ℝ :=
  piStar M c u 0 (betaZ M W z t β u ω)

/-- the forcing term `x + ∫ π*(z - r) + I` -/
noncomputable def GG (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β x τ : ℝ)
    (p p' q q' : ℝ → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  x + (∫ u in t..s, πp M c W t z β u ω * (z - M.r)) + JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω

/-- `e^{rs} ∫_t^s e^{-ru} G_u du` -/
noncomputable def YY (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β x τ : ℝ)
    (p p' q q' : ℝ → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  Real.exp (M.r * s) * ∫ u in t..s, Real.exp (-(M.r * u)) * GG M c W t z β x τ p p' q q' u ω

/-- the wealth `X = G + r Y` (variation of constants) -/
noncomputable def XX (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) (t z β x τ : ℝ)
    (p p' q q' : ℝ → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  GG M c W t z β x τ p p' q q' s ω + M.r * YY M c W t z β x τ p p' q q' s ω

variable {M : Model} {c : Coeffs} {W : ℝ≥0 → Ω → ℝ} {t z β x τ : ℝ} {p p' q q' : ℝ → ℝ}

section Cont

variable (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hp : Continuous p) (hp' : Continuous p')
  (hq : Continuous q) (hq' : Continuous q') {ω : Ω} (hω : Continuous fun s => W s ω)
include hc ht hp hp' hq hq' hω

lemma GG_cont : ContinuousOn (fun s => GG M c W t z β x τ p p' q q' s ω) (Icc t M.T) := by
  have h1 : ContinuousOn (fun u => πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
  have h2 : ContinuousOn (fun s => ∫ u in t..s, πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    fun s hs => (ftc_right ht.2 h1 hs).continuousWithinAt
  have h3 : Continuous (fun s : ℝ => JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω) :=
    (JR_cont W t τ p p' q q' hp hp' hq hq' ω hω).comp
      (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp
        (continuous_id.sub continuous_const)))
  exact (continuousOn_const.add h2).add h3.continuousOn

lemma YY_deriv : ∀ s ∈ Icc t M.T, HasDerivWithinAt (fun s => YY M c W t z β x τ p p' q q' s ω)
    (M.r * YY M c W t z β x τ p p' q q' s ω + GG M c W t z β x τ p p' q q' s ω) (Icc t M.T) s := by
  intro s hs
  have hG := GG_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hf : ContinuousOn (fun u => Real.exp (-(M.r * u)) * GG M c W t z β x τ p p' q q' u ω)
      (Icc t M.T) :=
    (Continuous.continuousOn (by fun_prop)).mul hG
  have h1 := ftc_right ht.2 hf hs
  have h2 : HasDerivAt (fun s => Real.exp (M.r * s)) (Real.exp (M.r * s) * M.r) s := by
    simpa using ((hasDerivAt_id s).const_mul M.r).exp
  have h3 := h2.hasDerivWithinAt.mul h1
  refine h3.congr_deriv ?_
  have : Real.exp (M.r * s) * Real.exp (-(M.r * s)) = 1 := by
    rw [← Real.exp_add]; simp
  unfold YY
  linear_combination (GG M c W t z β x τ p p' q q' s ω) * this

lemma YY_cont : ContinuousOn (fun s => YY M c W t z β x τ p p' q q' s ω) (Icc t M.T) :=
  fun s hs => (YY_deriv (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω s hs).continuousWithinAt

lemma XX_cont : ContinuousOn (fun s => XX M c W t z β x τ p p' q q' s ω) (Icc t M.T) :=
  (GG_cont hc ht hp hp' hq hq' hω).add (continuousOn_const.mul (YY_cont hc ht hp hp' hq hq' hω))

/-- the wealth equation (5.2), pathwise -/
lemma XX_eq {s : ℝ} (hs : s ∈ Icc t M.T) :
    XX M c W t z β x τ p p' q q' s ω = x + (∫ u in t..s, (M.r * XX M c W t z β x τ p p' q q' u ω
      + piStar M c u (XX M c W t z β x τ p p' q q' u ω) (betaZ M W z t β u ω) * (z - M.r)))
      + JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω := by
  have hsub : uIcc t s ⊆ Icc t M.T := by
    rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2
  have ii : ∀ f : ℝ → ℝ, ContinuousOn f (Icc t M.T) → IntervalIntegrable f volume t s :=
    fun f hf => (hf.mono hsub).intervalIntegrable
  have hG := GG_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hY := YY_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hX := XX_cont (z := z) (β := β) (x := x) (τ := τ) hc ht hp hp' hq hq' hω
  have hπ : ContinuousOn (fun u => πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
  have hftc : ∫ u in t..s, (M.r * YY M c W t z β x τ p p' q q' u ω
      + GG M c W t z β x τ p p' q q' u ω) = YY M c W t z β x τ p p' q q' s ω
        - YY M c W t z β x τ p p' q q' t ω :=
    ftc_icc ((continuousOn_const.mul hY).add hG) (YY_deriv hc ht hp hp' hq hq' hω) hs
  have hYt : YY M c W t z β x τ p p' q q' t ω = 0 := by simp [YY]
  have e1 : ∫ u in t..s, (M.r * XX M c W t z β x τ p p' q q' u ω
      + piStar M c u (XX M c W t z β x τ p p' q q' u ω) (betaZ M W z t β u ω) * (z - M.r))
      = M.r * (∫ u in t..s, XX M c W t z β x τ p p' q q' u ω)
        + ∫ u in t..s, πp M c W t z β u ω * (z - M.r) := by
    show ∫ u in t..s, (M.r * XX M c W t z β x τ p p' q q' u ω + πp M c W t z β u ω * (z - M.r))
      = _
    rw [intervalIntegral.integral_add
      (ii (fun u => M.r * XX M c W t z β x τ p p' q q' u ω) (continuousOn_const.mul hX)) (ii _ hπ),
      intervalIntegral.integral_const_mul]
  have e2 : ∫ u in t..s, XX M c W t z β x τ p p' q q' u ω
      = (∫ u in t..s, GG M c W t z β x τ p p' q q' u ω)
        + M.r * ∫ u in t..s, YY M c W t z β x τ p p' q q' u ω := by
    unfold XX
    rw [intervalIntegral.integral_add (ii _ hG)
      (ii (fun u => M.r * YY M c W t z β x τ p p' q q' u ω) (continuousOn_const.mul hY)),
      intervalIntegral.integral_const_mul]
  have e3 : ∫ u in t..s, (M.r * YY M c W t z β x τ p p' q q' u ω
      + GG M c W t z β x τ p p' q q' u ω)
      = M.r * (∫ u in t..s, YY M c W t z β x τ p p' q q' u ω)
        + ∫ u in t..s, GG M c W t z β x τ p p' q q' u ω := by
    rw [intervalIntegral.integral_add
      (ii (fun u => M.r * YY M c W t z β x τ p p' q q' u ω) (continuousOn_const.mul hY)) (ii _ hG),
      intervalIntegral.integral_const_mul]
  rw [e1, e2]
  have hGs : GG M c W t z β x τ p p' q q' s ω = x + (∫ u in t..s, πp M c W t z β u ω * (z - M.r))
      + JR W t τ p p' q q' ((s - t).toNNReal : ℝ) ω := rfl
  rw [show XX M c W t z β x τ p p' q q' s ω = GG M c W t z β x τ p p' q q' s ω
      + M.r * YY M c W t z β x τ p p' q q' s ω from rfl, hGs]
  rw [e3, hYt, sub_zero] at hftc
  linear_combination (-M.r) * hftc

end Cont

section Adapted

variable (P : Measure Ω) [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
  (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hτ : 0 ≤ τ) (hp : Continuous p)
  (hp' : Continuous p') (hq : Continuous q) (hq' : Continuous q')
include hW hc ht hτ hp' hq'

lemma GG_aesm {s : ℝ} (hs : s ∈ Icc t M.T) {u : ℝ} (hu : u ∈ Icc t s) :
    AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal]
      (GG M c W t z β x τ p p' q q' u) P := by
  have hπm : ∀ w ∈ Icc t u, AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal]
      (fun ω => πp M c W t z β w ω * (z - M.r)) P := by
    intro w hw
    have hmeas := betaZ_meas (M := M) W z t β ht.1 hw.1 (w := (s - t).toNNReal)
      (Real.toNNReal_le_toNNReal (by linarith [hw.2, hu.2]))
    show AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal] (fun ω => AA M c w * (betaZ M W z t β w ω - M.r) * (z - M.r)) P
    exact ((measurable_const.mul (hmeas.sub measurable_const)).mul
      measurable_const).aestronglyMeasurable
  have hint := integral_aesm (shiftFiltration W t (s - t).toNNReal) P (fun w ω => πp M c W t z β w ω * (z - M.r)) hu.1 hπm (by
    filter_upwards [hW.cont] with ω hω
    exact ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 (hu.2.trans hs.2))).mul
      continuousOn_const)
  have hJ := JR_aesm P W hW t τ hτ p p' q q' hp' hq' (s' := ((u - t).toNNReal : ℝ))
    (NNReal.coe_nonneg _) (w := (s - t).toNNReal)
    (by rw [Real.toNNReal_coe]; exact Real.toNNReal_le_toNNReal (by linarith [hu.2]))
  unfold GG
  exact (aestronglyMeasurable_const.add hint).add hJ

include hp hq in
lemma XX_aesm {s : ℝ} (hs : s ∈ Icc t M.T) :
    AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal]
      (XX M c W t z β x τ p p' q q' s) P := by
  have hY : AEStronglyMeasurable[shiftFiltration W t (s - t).toNNReal] (YY M c W t z β x τ p p' q q' s) P := by
    unfold YY
    refine AEStronglyMeasurable.const_mul ?_ _
    refine integral_aesm (shiftFiltration W t (s - t).toNNReal) P
      (fun u ω => Real.exp (-(M.r * u)) * GG M c W t z β x τ p p' q q' u ω) hs.1
      (fun u hu => (GG_aesm P hW hc ht hτ hp' hq' hs hu).const_mul _) ?_
    filter_upwards [hW.cont] with ω hω
    exact (Continuous.continuousOn (by fun_prop)).mul
      ((GG_cont hc ht hp hp' hq hq' hω).mono (Icc_subset_Icc le_rfl hs.2))
  exact (GG_aesm P hW hc ht hτ hp' hq' hs ⟨hs.1, le_rfl⟩).add (hY.const_mul _)

end Adapted

section Integrand

variable (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T)
include hc ht

lemma pi_ii {ω : Ω} (hω : Continuous fun s => W s ω) (X : ℝ → Ω → ℝ) :
    IntervalIntegrable (fun u => (piStar M c u (X u ω) (betaZ M W z t β u ω)) ^ 2) volume t M.T := by
  have h := ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).pow 2
  exact ContinuousOn.intervalIntegrable
    (u := fun u => (piStar M c u (X u ω) (betaZ M W z t β u ω)) ^ 2)
    (by rw [uIcc_of_le ht.2]; exact h)

lemma wI_eq {ω : Ω} (hω : Continuous fun s => W s ω) (X : ℝ → Ω → ℝ)
    (hpe : EqOn p (PP M c t z β) (Icc 0 (M.T - t))) (hqe : EqOn q (QQ M c t) (Icc 0 (M.T - t)))
    (w : ℝ≥0) : wealthIntegrand M W (piStar M c) z t β X w ω =
      if (w : ℝ) ≤ M.T - t then p w + q w * shiftBM W t w ω else 0 := by
  have hII := pi_ii (z := z) (β := β) hc ht hω X
  unfold wealthIntegrand
  by_cases hw : (w : ℝ) ≤ M.T - t
  · have hmem : (w : ℝ) ∈ Icc 0 (M.T - t) := ⟨w.2, hw⟩
    rw [if_pos ⟨by linarith, hII⟩, if_pos hw, integrand_eq M c W ht.1 z β _ w ω,
      ← hpe hmem, ← hqe hmem]
  · rw [if_neg (fun h => hw (by linarith [h.1])), if_neg hw]

omit hc in
lemma wI_sq_ii (X : ℝ → Ω → ℝ) (t' : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω ^ 2)
      volume 0 t'.val := by
  by_cases hII : IntervalIntegrable
      (fun u => (piStar M c u (X u ω) (betaZ M W z t β u ω)) ^ 2) volume t M.T
  · have hg : IntervalIntegrable (fun u => M.σ ^ 2 *
        (piStar M c (u + t) (X (u + t) ω) (betaZ M W z t β (u + t) ω)) ^ 2) volume 0 (M.T - t) := by
      have := (hII.comp_add_right t).const_mul (M.σ ^ 2)
      simpa using this
    have hgo := (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.2 ht.2)).1 hg
    have hind : IntegrableOn ((Iic (M.T - t)).indicator (fun u => M.σ ^ 2 *
        (piStar M c (u + t) (X (u + t) ω) (betaZ M W z t β (u + t) ω)) ^ 2)) (Ioc 0 t'.val) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic]
      exact hgo.mono_set (fun u hu => ⟨hu.2.1, hu.1⟩)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t'.2]
    refine hind.congr_fun (fun u hu => ?_) measurableSet_Ioc
    have hu0 : ((u.toNNReal : ℝ)) = u := Real.coe_toNNReal _ hu.1.le
    unfold wealthIntegrand
    rw [hu0]
    by_cases h : u ≤ M.T - t
    · rw [indicator_of_mem (show u ∈ Iic (M.T - t) from h), if_pos ⟨by linarith, hII⟩,
        add_comm u t]
      ring
    · rw [indicator_of_notMem (show u ∉ Iic (M.T - t) from h),
        if_neg (fun h' => h (by linarith [h'.1]))]
      simp
  · have : (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω ^ 2) =
        fun _ => 0 := by
      funext u
      unfold wealthIntegrand
      rw [if_neg (fun h => hII h.2)]
      simp
    rw [this]
    exact intervalIntegrable_const

end Integrand

end Wealth

section Main

variable {Ω : Type*} [MeasurableSpace Ω]

lemma extensions {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T)
    (z β : ℝ) : ∃ p p' q q' : ℝ → ℝ, (∀ u, HasDerivAt p (p' u) u) ∧ Continuous p' ∧
      (∀ u, HasDerivAt q (q' u) u) ∧ Continuous q' ∧ EqOn p (PP M c t z β) (Icc 0 (M.T - t)) ∧
      EqOn q (QQ M c t) (Icc 0 (M.T - t)) := by
  obtain ⟨p, p', hp, hp', hpe⟩ := c1_extend (sub_nonneg.2 ht.2) (c1_PP hc ht z β)
  obtain ⟨q, q', hq, hq', hqe⟩ := c1_extend (sub_nonneg.2 ht.2) (c1_QQ hc ht)
  exact ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩

theorem XX_inside (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) (x β : ℝ) (p p' q q' : ℝ → ℝ) (hp : ∀ u, HasDerivAt p (p' u) u)
    (hp' : Continuous p') (hq : ∀ u, HasDerivAt q (q' u) u) (hq' : Continuous q')
    (hpe : EqOn p (PP M c t z β) (Icc 0 (M.T - t))) (hqe : EqOn q (QQ M c t) (Icc 0 (M.T - t))) :
    IsInsideWealth M P W (piStar M c) z t x β (XX M c W t z β x (M.T - t) p p' q q') := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun u => (hp u).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun u => (hq u).continuousAt
  have hτ : 0 ≤ M.T - t := sub_nonneg.2 ht.2
  refine ⟨fun s hs => XX_aesm P hW hc ht hτ hpc hp' hqc hq' hs,
    ?_, ?_, fun v ω => JR W t (M.T - t) p p' q q' (v : ℝ) ω, ?_, ?_⟩
  · filter_upwards [hW.cont] with ω hω
    exact XX_cont hc ht hpc hp' hqc hq' hω
  · filter_upwards [hW.cont] with ω hω
    exact pi_ii hc ht hω _
  · exact SmoothAmbEq.Gaussian.ito_integral_affine P W hW t (M.T - t) hτ p p' q q' hp hq hp' hq'
      _ (fun t' ω => wI_sq_ii ht _ t' ω)
      (by filter_upwards [hW.cont] with ω hω; exact wI_eq hc ht hω _ hpe hqe)
  · intro s hs
    filter_upwards [hW.cont] with ω hω
    exact XX_eq hc ht hpc hp' hqc hq' hω hs

theorem pi_exists (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) (x β : ℝ) : ∃ X, IsInsideWealth M P W (piStar M c) z t x β X := by
  obtain ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩ := extensions hc ht z β
  exact ⟨_, XX_inside M c hc P W hW z ht x β p p' q q' hp hp' hq hq' hpe hqe⟩

theorem pi_unique (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) (x β : ℝ) (X Y : ℝ → Ω → ℝ)
    (hX : IsInsideWealth M P W (piStar M c) z t x β X)
    (hY : IsInsideWealth M P W (piStar M c) z t x β Y) :
    ∀ᵐ ω ∂P, ∀ s ∈ Icc t M.T, X s ω = Y s ω := by
  obtain ⟨-, hXc, -, IX, hIX, hXeq⟩ := hX
  obtain ⟨-, hYc, -, IY, hIY, hYeq⟩ := hY
  obtain ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩ := extensions hc ht z β
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun u => (hp u).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun u => (hq u).continuousAt
  have hHeq : wealthIntegrand M W (piStar M c) z t β Y =
      wealthIntegrand M W (piStar M c) z t β X := rfl
  rw [hHeq] at hIY
  have hHm : ∀ᵐ ω ∂P, AEStronglyMeasurable
      (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω) volume := by
    filter_upwards [hW.cont] with ω hω
    have h := wI_eq hc ht hω X hpe hqe
    have : (fun u : ℝ => wealthIntegrand M W (piStar M c) z t β X u.toNNReal ω) =
        fun u => if ((u.toNNReal : ℝ)) ≤ M.T - t then
          p u.toNNReal + q u.toNNReal * shiftBM W t u.toNNReal ω else 0 :=
      funext fun u => h u.toNNReal
    rw [this]
    have hb := bbf_cont W t ω hω
    have hcoe : Continuous fun u : ℝ => ((u.toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp continuous_real_toNNReal
    exact (Measurable.ite (measurableSet_le hcoe.measurable measurable_const)
      ((hpc.comp hcoe).add ((hqc.comp hcoe).mul hb)).measurable
      measurable_const).aestronglyMeasurable
  have hI : ∀ v, IX v =ᵐ[P] IY v := fun v =>
    SmoothAmbEq.Gaussian.ito_integral_unique P W hW t _ IX IY hHm hIX hIY v
  have hT : t ≤ M.T := ht.2
  set D : Set ℝ := insert t (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ)) with hD
  have hDc : D.Countable :=
    ((Set.countable_range _).mono Set.inter_subset_right).insert t
  have hDsub : D ⊆ Icc t M.T := by
    intro s hs
    rcases hs with rfl | ⟨hs, -⟩
    · exact ⟨le_rfl, hT⟩
    · exact ⟨hs.1.le, hs.2.le⟩
  have hclos : Icc t M.T ⊆ closure D := by
    by_cases h : t < M.T
    · have h1 : Ioo t M.T ⊆ closure (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      rw [← closure_Ioo h.ne]
      calc closure (Ioo t M.T) ⊆ closure (closure (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ))) :=
            closure_mono h1
        _ = closure (Ioo t M.T ∩ Set.range (Rat.cast : ℚ → ℝ)) := closure_closure
        _ ⊆ closure D := closure_mono (Set.subset_insert _ _)
    · intro s hs
      have : s = t := le_antisymm (by linarith [hs.2, not_lt.mp h]) hs.1
      rw [this]
      exact subset_closure (Set.mem_insert _ _)
  have hae : ∀ᵐ ω ∂P, ∀ s ∈ D, X s ω - Y s ω = 0 + ∫ u in t..s, M.r * (X u ω - Y u ω) := by
    rw [ae_ball_iff hDc]
    intro s hs
    have hs' := hDsub hs
    filter_upwards [hXeq s hs', hYeq s hs', hI (s - t).toNNReal, hXc, hYc, hW.cont]
      with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3]
    have hsub : uIcc t s ⊆ Icc t M.T := by
      rw [uIcc_of_le hs'.1]; exact Icc_subset_Icc le_rfl hs'.2
    have hπ : ContinuousOn (fun u => piStar M c u 0 (betaZ M W z t β u ω) * (z - M.r))
        (Icc t M.T) :=
      ((pi_cont hc W z t β ω h6).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
    have i1 : IntervalIntegrable (fun u => M.r * X u ω +
        piStar M c u (X u ω) (betaZ M W z t β u ω) * (z - M.r)) volume t s :=
      ContinuousOn.intervalIntegrable (((continuousOn_const.mul h4).add hπ).mono hsub)
    have i2 : IntervalIntegrable (fun u => M.r * Y u ω +
        piStar M c u (Y u ω) (betaZ M W z t β u ω) * (z - M.r)) volume t s :=
      ContinuousOn.intervalIntegrable (((continuousOn_const.mul h5).add hπ).mono hsub)
    have e := intervalIntegral.integral_sub i1 i2
    have e2 : ∫ u in t..s, ((M.r * X u ω + piStar M c u (X u ω) (betaZ M W z t β u ω) * (z - M.r))
        - (M.r * Y u ω + piStar M c u (Y u ω) (betaZ M W z t β u ω) * (z - M.r)))
        = ∫ u in t..s, M.r * (X u ω - Y u ω) := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [piStar_eq]
      ring
    rw [e2] at e
    linarith
  filter_upwards [hae, hXc, hYc] with ω h1 h2 h3
  have hDf : ContinuousOn (fun s => X s ω - Y s ω) (Icc t M.T) := h2.sub h3
  have hF : ContinuousOn (fun s => 0 + ∫ u in t..s, M.r * (X u ω - Y u ω)) (Icc t M.T) :=
    fun s hs => ((ftc_right hT (continuousOn_const.mul hDf) hs).const_add 0).continuousWithinAt
  have hEq : EqOn (fun s => X s ω - Y s ω) (fun s => 0 + ∫ u in t..s, M.r * (X u ω - Y u ω))
      (Icc t M.T) :=
    Set.EqOn.of_subset_closure (fun s hs => h1 s hs) hDf hF hDsub hclos
  have hlin := lin_unique hT hDf hEq
  intro s hs
  have := hlin s hs
  simp only [zero_mul] at this
  linarith

end Main

end PiI

namespace SmoothAmbEq.Gaussian

theorem pi_star_condition_i' (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    AdmissibleI M P W (piStar M c) := by
  intro z t ht x β
  exact ⟨PiI.pi_exists M c hc P W hW z ht x β,
    fun X Y hX hY => PiI.pi_unique M c hc P W hW z ht x β X Y hX hY⟩

end SmoothAmbEq.Gaussian



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace St1

open SmoothAmbEq.Gaussian PiI

/-- the time derivative of `f^z(·, y)` prescribed by (5.10) -/
noncomputable def ftime (M : Model) (c : Coeffs) (z s y : ℝ) : ℝ :=
  1 / 2 * ((2 * M.ζ s * c.m₁ s - (a₁ M s (c.m₂ s) (c.m₃ s)) ^ 2) / M.σ ^ 2) * y ^ 2
    + (((1 + M.ζ s * c.m₂ s) * a₁ M s (c.m₂ s) (c.m₃ s) + M.ζ s * c.m₂ s) / M.σ ^ 2) * y * z
    + 1 / 2 * ((-2 * M.ζ s * c.m₂ s - M.ζ s ^ 2 * c.m₂ s ^ 2) / M.σ ^ 2) * z ^ 2
    + ((M.ζ s * c.m₄ s - a₁ M s (c.m₂ s) (c.m₃ s) * a₂ M s (c.m₂ s) (c.m₃ s) * c.m₅ s
        - M.r * M.ζ s * c.m₁ s) / M.σ ^ 2) * y
    + (((1 + M.ζ s * c.m₂ s) * a₂ M s (c.m₂ s) (c.m₃ s) * c.m₅ s
        - M.r * (1 + M.ζ s * c.m₂ s)) / M.σ ^ 2) * z
    + ((-(1 / 2) * (a₂ M s (c.m₂ s) (c.m₃ s)) ^ 2 * c.m₅ s ^ 2 + 1 / 2 * M.r ^ 2
        - 1 / 2 * M.ζ s ^ 2 * c.m₁ s - M.r * M.ζ s * c.m₄ s) / M.σ ^ 2)

/-- The HJB equation (5.14) divided by `g^z`: along `π*`, the drift of `log(-k g^z)` plus half
its squared volatility vanishes. -/
lemma hjb_res {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    {s : ℝ} (hs : s ∈ Icc 0 M.T) (z y : ℝ) :
    ftime M c z s y + M.ζ s / M.σ ^ 2 * (z - y) * (c.m₁ s * y + c.m₂ s * z + c.m₄ s)
      + 1 / 2 * (M.ζ s ^ 2 / M.σ ^ 2) * c.m₁ s
      - M.k * Real.exp (M.r * (M.T - s)) * (AA M c s * (y - M.r)) * (z - M.r)
      + 1 / 2 * (M.ζ s / M.σ * (c.m₁ s * y + c.m₂ s * z + c.m₄ s)
          - M.k * M.σ * Real.exp (M.r * (M.T - s)) * (AA M c s * (y - M.r))) ^ 2 = 0 := by
  have hD := hc.1
  have h45 := (lemma_5_3 M c hc P W hW).1 s hs
  have hσ := M.hσ
  have hk : M.k ≠ 0 := M.hk.ne'
  have hd := (hD s hs).ne'
  have hz : M.ζ s ≠ 0 := (zeta_pos M hs.1).ne'
  have key : a₂ M s (c.m₂ s) (c.m₃ s) * (c.m₂ s + c.m₃ s)
      = a₁ M s (c.m₂ s) (c.m₃ s) - M.ζ s * c.m₂ s - 1 := by
    unfold a₁ a₂
    have hinv : ((M.ζ s)⁻¹ - M.α * c.m₃ s) * ((M.ζ s)⁻¹ - M.α * c.m₃ s)⁻¹ = 1 :=
      mul_inv_cancel₀ hd
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-(1 + M.ζ s * c.m₂ s)) * hinv
  have hA1 : a₁ M s (c.m₂ s) (c.m₃ s)
      = a₂ M s (c.m₂ s) (c.m₃ s) * (c.m₂ s + c.m₃ s) + M.ζ s * c.m₂ s + 1 := by
    linarith [key]
  set E := Real.exp (M.r * (M.T - s)) with hE
  have hEi : Real.exp (-M.r * (M.T - s)) = E⁻¹ := by
    rw [hE, ← Real.exp_neg]; ring_nf
  have hEpos : E ≠ 0 := (Real.exp_pos _).ne'
  simp only [ftime, AA, hEi, h45.1, h45.2, hA1]
  field_simp
  ring

/-- A `C¹` function on `[a, b]` extends to a globally `C¹` function, with derivative extending
the given one. -/
lemma c1_extend2 {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg'c : ContinuousOn g' (Icc a b))
    (hg' : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s) :
    ∃ p p' : ℝ → ℝ, (∀ u, HasDerivAt p (p' u) u) ∧ Continuous p' ∧ EqOn p g (Icc a b) ∧
      EqOn p' g' (Icc a b) := by
  set cl : ℝ → ℝ := fun u => max a (min u b) with hcl
  have hclc : Continuous cl := by fun_prop
  have hclm : ∀ u, cl u ∈ Icc a b := fun u => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcli : ∀ u ∈ Icc a b, cl u = u := fun u hu => by
    simp [hcl, min_eq_left hu.2, max_eq_right hu.1]
  have hk : Continuous fun u => g' (cl u) :=
    hg'c.comp_continuous hclc hclm
  refine ⟨fun u => g a + ∫ w in a..u, g' (cl w), fun u => g' (cl u), fun u => ?_, hk, ?_, ?_⟩
  · exact (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt).const_add _
  · intro u hu
    simp only
    have : ∫ w in a..u, g' (cl w) = ∫ w in a..u, g' w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le hu.1] at hw
      simp only [hcli w ⟨hw.1, hw.2.trans hu.2⟩]
    rw [this, ftc_icc hg'c hg' hu]
    ring
  · intro u hu
    simp only [hcli u hu]

lemma zeta_deriv (M : Model) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt M.ζ (-(M.ζ s) ^ 2 / M.σ ^ 2) s := by
  have hσ := M.hσ
  have hσ₀ := M.hσ₀
  have hd : 0 < M.σ ^ 2 + s * M.σ₀ ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hs (sq_nonneg _))
  have h := (hasDerivAt_const s (M.σ ^ 2 * M.σ₀ ^ 2)).div
    (((hasDerivAt_id s).mul_const (M.σ₀ ^ 2)).const_add (M.σ ^ 2)) hd.ne'
  have e : M.ζ = fun s => M.σ ^ 2 * M.σ₀ ^ 2 / (M.σ ^ 2 + id s * M.σ₀ ^ 2) := by
    funext s; simp [Model.ζ]
  rw [e]
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- the derivatives of `mᵢ` prescribed by (5.10) -/
noncomputable def dm1 (M : Model) (c : Coeffs) (s : ℝ) : ℝ :=
  (2 * M.ζ s * c.m₁ s - (a₁ M s (c.m₂ s) (c.m₃ s)) ^ 2) / M.σ ^ 2
noncomputable def dm2 (M : Model) (c : Coeffs) (s : ℝ) : ℝ :=
  ((1 + M.ζ s * c.m₂ s) * a₁ M s (c.m₂ s) (c.m₃ s) + M.ζ s * c.m₂ s) / M.σ ^ 2
noncomputable def dm3 (M : Model) (c : Coeffs) (s : ℝ) : ℝ :=
  (-2 * M.ζ s * c.m₂ s - M.ζ s ^ 2 * c.m₂ s ^ 2) / M.σ ^ 2
noncomputable def dm4 (M : Model) (c : Coeffs) (s : ℝ) : ℝ :=
  (M.ζ s * c.m₄ s - a₁ M s (c.m₂ s) (c.m₃ s) * a₂ M s (c.m₂ s) (c.m₃ s) * c.m₅ s
      - M.r * M.ζ s * c.m₁ s) / M.σ ^ 2
noncomputable def dm5 (M : Model) (c : Coeffs) (s : ℝ) : ℝ :=
  ((1 + M.ζ s * c.m₂ s) * a₂ M s (c.m₂ s) (c.m₃ s) * c.m₅ s
      - M.r * (1 + M.ζ s * c.m₂ s)) / M.σ ^ 2
noncomputable def dm6 (M : Model) (c : Coeffs) (s : ℝ) : ℝ :=
  (-(1 / 2) * (a₂ M s (c.m₂ s) (c.m₃ s)) ^ 2 * c.m₅ s ^ 2 + 1 / 2 * M.r ^ 2
      - 1 / 2 * M.ζ s ^ 2 * c.m₁ s - M.r * M.ζ s * c.m₄ s) / M.σ ^ 2

lemma ftime_eq (M : Model) (c : Coeffs) (z s y : ℝ) :
    ftime M c z s y = 1 / 2 * dm1 M c s * y ^ 2 + dm2 M c s * y * z + 1 / 2 * dm3 M c s * z ^ 2
      + dm4 M c s * y + dm5 M c s * z + dm6 M c s := by
  simp only [ftime, dm1, dm2, dm3, dm4, dm5, dm6]

/-- global `C¹` extensions of the data, off `[0, T]` -/
structure Ext where
  (m1 m2 m3 m4 m5 m6 d1 d2 d3 d4 d5 d6 zt dz p p' q q' : ℝ → ℝ)

structure Ext.Good (M : Model) (c : Coeffs) (t z β : ℝ) (e : Ext) : Prop where
  h1 : ∀ u, HasDerivAt e.m1 (e.d1 u) u
  h2 : ∀ u, HasDerivAt e.m2 (e.d2 u) u
  h3 : ∀ u, HasDerivAt e.m3 (e.d3 u) u
  h4 : ∀ u, HasDerivAt e.m4 (e.d4 u) u
  h5 : ∀ u, HasDerivAt e.m5 (e.d5 u) u
  h6 : ∀ u, HasDerivAt e.m6 (e.d6 u) u
  hz : ∀ u, HasDerivAt e.zt (e.dz u) u
  hp : ∀ u, HasDerivAt e.p (e.p' u) u
  hq : ∀ u, HasDerivAt e.q (e.q' u) u
  c1 : Continuous e.d1
  c2 : Continuous e.d2
  c3 : Continuous e.d3
  c4 : Continuous e.d4
  c5 : Continuous e.d5
  c6 : Continuous e.d6
  cz : Continuous e.dz
  cp : Continuous e.p'
  cq : Continuous e.q'
  e1 : EqOn e.m1 c.m₁ (Icc 0 M.T)
  e2 : EqOn e.m2 c.m₂ (Icc 0 M.T)
  e3 : EqOn e.m3 c.m₃ (Icc 0 M.T)
  e4 : EqOn e.m4 c.m₄ (Icc 0 M.T)
  e5 : EqOn e.m5 c.m₅ (Icc 0 M.T)
  e6 : EqOn e.m6 c.m₆ (Icc 0 M.T)
  f1 : EqOn e.d1 (dm1 M c) (Icc 0 M.T)
  f2 : EqOn e.d2 (dm2 M c) (Icc 0 M.T)
  f3 : EqOn e.d3 (dm3 M c) (Icc 0 M.T)
  f4 : EqOn e.d4 (dm4 M c) (Icc 0 M.T)
  f5 : EqOn e.d5 (dm5 M c) (Icc 0 M.T)
  f6 : EqOn e.d6 (dm6 M c) (Icc 0 M.T)
  ez : EqOn e.zt M.ζ (Icc 0 M.T)
  fz : EqOn e.dz (fun s => -(M.ζ s) ^ 2 / M.σ ^ 2) (Icc 0 M.T)
  ep : EqOn e.p (PP M c t z β) (Icc 0 (M.T - t))
  eq : EqOn e.q (QQ M c t) (Icc 0 (M.T - t))

lemma ext_exists {M : Model} {c : Coeffs} (hc : SolvesODE510 M c) {t : ℝ} (ht : t ∈ Icc 0 M.T)
    (z β : ℝ) : ∃ e : Ext, e.Good M c t z β := by
  have hT := M.hT.le
  have hc' := hc
  obtain ⟨hD, h1, h2, h3, h4, h5, h6, -⟩ := hc'
  have cm : ∀ {g g' : ℝ → ℝ}, (∀ s ∈ Icc 0 M.T, HasDerivWithinAt g (g' s) (Icc 0 M.T) s) →
      ContinuousOn g (Icc 0 M.T) := fun h s hs => (h s hs).continuousWithinAt
  have k1 := cm h1
  have k2 := cm h2
  have k3 := cm h3
  have k4 := cm h4
  have k5 := cm h5
  have k6 := cm h6
  have kz := (c1_zeta M).cont
  have kzi := (c1_zinv M).cont
  have ka1 : ContinuousOn (fun s => a₁ M s (c.m₂ s) (c.m₃ s)) (Icc 0 M.T) := by
    show ContinuousOn (fun s => (1 + M.ζ s * c.m₂ s) * ((M.ζ s)⁻¹ + M.α * c.m₂ s) /
      ((M.ζ s)⁻¹ - M.α * c.m₃ s)) _
    exact ((continuousOn_const.add (kz.mul k2)).mul (kzi.add (continuousOn_const.mul k2))).div
      (kzi.sub (continuousOn_const.mul k3)) (fun s hs => (hD s hs).ne')
  have ka2 : ContinuousOn (fun s => a₂ M s (c.m₂ s) (c.m₃ s)) (Icc 0 M.T) := by
    show ContinuousOn (fun s => M.α * (1 + M.ζ s * c.m₂ s) / ((M.ζ s)⁻¹ - M.α * c.m₃ s)) _
    exact (continuousOn_const.mul (continuousOn_const.add (kz.mul k2))).div
      (kzi.sub (continuousOn_const.mul k3)) (fun s hs => (hD s hs).ne')
  obtain ⟨m1, d1, hm1, hd1, em1, ed1⟩ := c1_extend2 (g' := dm1 M c) hT
    ((((continuousOn_const.mul kz).mul k1).sub (ka1.pow 2)).div_const _) h1
  obtain ⟨m2, d2, hm2, hd2, em2, ed2⟩ := c1_extend2 (g' := dm2 M c) hT
    ((((continuousOn_const.add (kz.mul k2)).mul ka1).add (kz.mul k2)).div_const _) h2
  obtain ⟨m3, d3, hm3, hd3, em3, ed3⟩ := c1_extend2 (g' := dm3 M c) hT
    ((((continuousOn_const.mul kz).mul k2).sub ((kz.pow 2).mul (k2.pow 2))).div_const _) h3
  obtain ⟨m4, d4, hm4, hd4, em4, ed4⟩ := c1_extend2 (g' := dm4 M c) hT
    ((((kz.mul k4).sub ((ka1.mul ka2).mul k5)).sub ((continuousOn_const.mul kz).mul k1)).div_const _) h4
  obtain ⟨m5, d5, hm5, hd5, em5, ed5⟩ := c1_extend2 (g' := dm5 M c) hT
    (((((continuousOn_const.add (kz.mul k2)).mul ka2).mul k5).sub
      (continuousOn_const.mul (continuousOn_const.add (kz.mul k2)))).div_const _) h5
  obtain ⟨m6, d6, hm6, hd6, em6, ed6⟩ := c1_extend2 (g' := dm6 M c) hT
    (((((continuousOn_const.mul (ka2.pow 2)).mul (k5.pow 2)).add continuousOn_const).sub
      ((continuousOn_const.mul (kz.pow 2)).mul k1)).sub ((continuousOn_const.mul kz).mul k4)
      |>.div_const _) h6
  obtain ⟨zt, dz, hzt, hdz, ezt, edz⟩ := c1_extend2 (g := M.ζ)
    (g' := fun s => -(M.ζ s) ^ 2 / M.σ ^ 2) hT ((kz.pow 2).neg.div_const _)
    (fun s hs => (zeta_deriv M hs.1).hasDerivWithinAt)
  obtain ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩ := extensions hc ht z β
  exact ⟨⟨m1, m2, m3, m4, m5, m6, d1, d2, d3, d4, d5, d6, zt, dz, p, p', q, q'⟩,
    ⟨hm1, hm2, hm3, hm4, hm5, hm6, hzt, hp, hq, hd1, hd2, hd3, hd4, hd5, hd6, hdz, hp', hq',
      em1, em2, em3, em4, em5, em6, ed1, ed2, ed3, ed4, ed5, ed6, ezt, edz, hpe, hqe⟩⟩

section Path

variable {Ω : Type*} [MeasurableSpace Ω]
variable (M : Model) (c : Coeffs) (e : Ext) (W : ℝ≥0 → Ω → ℝ) (t z β x : ℝ) (ω : Ω)

noncomputable def Bv (v : ℝ) : ℝ := shiftBM W t v.toNNReal ω
noncomputable def Ev (v : ℝ) : ℝ := Real.exp (M.r * (M.T - (t + v)))
noncomputable def dEv (v : ℝ) : ℝ := -M.r * Ev M t v
noncomputable def mu (v : ℝ) : ℝ := e.zt (t + v) * (β / M.ζ t + z * v / M.σ ^ 2)
noncomputable def dmu (v : ℝ) : ℝ :=
  e.dz (t + v) * (β / M.ζ t + z * v / M.σ ^ 2) + e.zt (t + v) * (z / M.σ ^ 2)
noncomputable def ka (v : ℝ) : ℝ := e.zt (t + v) / M.σ
noncomputable def dka (v : ℝ) : ℝ := e.dz (t + v) / M.σ

noncomputable def F0 (v : ℝ) : ℝ :=
  1 / 2 * e.m1 (t + v) * mu M e t z β v ^ 2 + e.m2 (t + v) * mu M e t z β v * z
    + 1 / 2 * e.m3 (t + v) * z ^ 2 + e.m4 (t + v) * mu M e t z β v + e.m5 (t + v) * z
    + e.m6 (t + v)
noncomputable def dF0 (v : ℝ) : ℝ :=
  1 / 2 * (e.d1 (t + v) * mu M e t z β v ^ 2 + e.m1 (t + v) * (2 * mu M e t z β v * dmu M e t z β v))
    + (e.d2 (t + v) * mu M e t z β v * z + e.m2 (t + v) * dmu M e t z β v * z)
    + 1 / 2 * e.d3 (t + v) * z ^ 2
    + (e.d4 (t + v) * mu M e t z β v + e.m4 (t + v) * dmu M e t z β v) + e.d5 (t + v) * z
    + e.d6 (t + v)
noncomputable def c0 (v : ℝ) : ℝ := -M.k * Ev M t v * x + F0 M e t z β v
noncomputable def dc0 (v : ℝ) : ℝ := -M.k * dEv M t v * x + dF0 M e t z β v
noncomputable def aa (v : ℝ) : ℝ :=
  e.m1 (t + v) * mu M e t z β v * ka M e t v + e.m2 (t + v) * z * ka M e t v
    + e.m4 (t + v) * ka M e t v - M.k * Ev M t v * e.p v
noncomputable def daa (v : ℝ) : ℝ :=
  e.d1 (t + v) * mu M e t z β v * ka M e t v + e.m1 (t + v) * dmu M e t z β v * ka M e t v
    + e.m1 (t + v) * mu M e t z β v * dka M e t v
    + (e.d2 (t + v) * z * ka M e t v + e.m2 (t + v) * z * dka M e t v)
    + (e.d4 (t + v) * ka M e t v + e.m4 (t + v) * dka M e t v)
    - M.k * (dEv M t v * e.p v + Ev M t v * e.p' v)
noncomputable def bq (v : ℝ) : ℝ := e.m1 (t + v) * ka M e t v ^ 2 - M.k * Ev M t v * e.q v
noncomputable def dbq (v : ℝ) : ℝ :=
  e.d1 (t + v) * ka M e t v ^ 2 + e.m1 (t + v) * (2 * ka M e t v * dka M e t v)
    - M.k * (dEv M t v * e.q v + Ev M t v * e.q' v)

variable {M c e t z β x}

lemma hd_Ev (v : ℝ) : HasDerivAt (Ev M t) (dEv M t v) v := by
  have h := ((((hasDerivAt_id v).const_add t).const_sub M.T).const_mul M.r).exp
  refine h.congr_deriv ?_
  simp only [Ev, dEv, id]; ring

lemma hd_sh {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (v : ℝ) :
    HasDerivAt (fun v => g (t + v)) (g' (t + v)) v :=
  HasDerivAt.comp_const_add t v (hg (t + v))

variable (hg : e.Good M c t z β)
include hg

lemma hd_mu (v : ℝ) : HasDerivAt (mu M e t z β) (dmu M e t z β v) v := by
  have h := (hd_sh (t := t) hg.hz v).mul (((hasDerivAt_id v).const_mul z |>.div_const (M.σ ^ 2)).const_add
    (β / M.ζ t))
  refine h.congr_deriv ?_
  simp only [dmu, id]; ring

lemma hd_ka (v : ℝ) : HasDerivAt (ka M e t) (dka M e t v) v :=
  (hd_sh (t := t) hg.hz v).div_const _

lemma hd_F0 (v : ℝ) : HasDerivAt (F0 M e t z β) (dF0 M e t z β v) v := by
  have hmu := hd_mu hg v
  have h := ((((((hd_sh (t := t) hg.h1 v).const_mul (1 / 2)).mul (hmu.pow 2)).add
    (((hd_sh (t := t) hg.h2 v).mul hmu).mul_const z)).add
    (((hd_sh (t := t) hg.h3 v).const_mul (1 / 2)).mul_const (z ^ 2))).add
    ((hd_sh (t := t) hg.h4 v).mul hmu)).add ((hd_sh (t := t) hg.h5 v).mul_const z) |>.add
    (hd_sh (t := t) hg.h6 v)
  refine h.congr_deriv ?_
  simp only [dF0, Pi.pow_apply]; push_cast; ring

lemma hd_c0 (v : ℝ) : HasDerivAt (c0 M e t z β x) (dc0 M e t z β x v) v := by
  have h := (((hd_Ev (M := M) (t := t) v).const_mul (-M.k)).mul_const x).add (hd_F0 hg v)
  refine h.congr_deriv ?_
  simp only [dc0]

lemma hd_aa (v : ℝ) : HasDerivAt (aa M e t z β) (daa M e t z β v) v := by
  have hmu := hd_mu hg v
  have hka := hd_ka hg v
  have h := (((((hd_sh (t := t) hg.h1 v).mul hmu).mul hka).add
    (((hd_sh (t := t) hg.h2 v).mul_const z).mul hka)).add ((hd_sh (t := t) hg.h4 v).mul hka)).sub
    (((hd_Ev (M := M) (t := t) v).const_mul M.k).mul (hg.hp v))
  refine h.congr_deriv ?_
  simp only [daa, Pi.mul_apply]; ring

lemma hd_bq (v : ℝ) : HasDerivAt (bq M e t) (dbq M e t v) v := by
  have hka := hd_ka hg v
  have h := ((hd_sh (t := t) hg.h1 v).mul (hka.pow 2)).sub
    (((hd_Ev (M := M) (t := t) v).const_mul M.k).mul (hg.hq v))
  refine h.congr_deriv ?_
  simp only [dbq, Pi.pow_apply]; push_cast; ring

lemma cont_all : Continuous (aa M e t z β) ∧ Continuous (daa M e t z β) ∧ Continuous (bq M e t) ∧
    Continuous (dbq M e t) := by
  have k1 : Continuous e.m1 := continuous_iff_continuousAt.2 fun u => (hg.h1 u).continuousAt
  have k2 : Continuous e.m2 := continuous_iff_continuousAt.2 fun u => (hg.h2 u).continuousAt
  have k4 : Continuous e.m4 := continuous_iff_continuousAt.2 fun u => (hg.h4 u).continuousAt
  have kz : Continuous e.zt := continuous_iff_continuousAt.2 fun u => (hg.hz u).continuousAt
  have kp : Continuous e.p := continuous_iff_continuousAt.2 fun u => (hg.hp u).continuousAt
  have kq : Continuous e.q := continuous_iff_continuousAt.2 fun u => (hg.hq u).continuousAt
  have d1 := hg.c1
  have d2 := hg.c2
  have d4 := hg.c4
  have dz := hg.cz
  have dp := hg.cp
  have dq := hg.cq
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold aa mu ka Ev; fun_prop
  · unfold daa mu dmu ka dka dEv Ev; fun_prop
  · unfold bq ka Ev; fun_prop
  · unfold dbq ka dka dEv Ev; fun_prop

omit hg in
lemma B_cont (hω : Continuous fun s => W s ω) : Continuous (Bv W t ω) :=
  bbf_cont W t ω hω

end Path

section Rem

variable {Ω : Type*} [MeasurableSpace Ω]
variable (M : Model) (c : Coeffs) (e : Ext) (W : ℝ≥0 → Ω → ℝ) (t z β x : ℝ) (ω : Ω)

noncomputable def Iv (v : ℝ) : ℝ :=
  (∫ u in t..(t + v), πp M c W t z β u ω * (z - M.r))
    - ((∫ u in (0 : ℝ)..v, e.p' u * shiftBM W t u.toNNReal ω)
      + 1 / 2 * ∫ u in (0 : ℝ)..v, e.q' u * shiftBM W t u.toNNReal ω ^ 2)
    - 1 / 2 * ∫ u in (0 : ℝ)..v, e.q u
noncomputable def dIv (v : ℝ) : ℝ :=
  πp M c W t z β (t + v) ω * (z - M.r)
    - (e.p' v * shiftBM W t v.toNNReal ω + 1 / 2 * (e.q' v * shiftBM W t v.toNNReal ω ^ 2))
    - 1 / 2 * e.q v
noncomputable def Yv (v : ℝ) : ℝ := YY M c W t z β x (M.T - t) e.p e.p' e.q e.q' (t + v) ω
noncomputable def Gv (v : ℝ) : ℝ := GG M c W t z β x (M.T - t) e.p e.p' e.q e.q' (t + v) ω
noncomputable def Rv (v : ℝ) : ℝ :=
  -M.k * Ev M t v * Iv M c e W t z β ω v - M.k * M.r * Ev M t v * Yv M c e W t z β x ω v
noncomputable def dRv (v : ℝ) : ℝ :=
  -M.k * (dEv M t v * Iv M c e W t z β ω v + Ev M t v * dIv M c e W t z β ω v)
    - M.k * M.r * (dEv M t v * Yv M c e W t z β x ω v
      + Ev M t v * (M.r * Yv M c e W t z β x ω v + Gv M c e W t z β x ω v))
noncomputable def Jv (v : ℝ) : ℝ :=
  daa M e t z β v * Bv W t ω v + 1 / 2 * dbq M e t v * Bv W t ω v ^ 2 + 1 / 2 * bq M e t v
    + 1 / 2 * (aa M e t z β v + bq M e t v * Bv W t ω v) ^ 2
noncomputable def Dv (v : ℝ) : ℝ :=
  c0 M e t z β x v + Rv M c e W t z β x ω v + ∫ u in (0 : ℝ)..v, Jv M e W t z β ω u

variable {M c e W t z β x ω}
variable (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hg : e.Good M c t z β)
  (hω : Continuous fun s => W s ω)
include hc ht hg hω

lemma mapsT : MapsTo (fun v => t + v) (Icc 0 (M.T - t)) (Icc t M.T) :=
  fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩

lemma hd_Iv {v : ℝ} (hv : v ∈ Icc 0 (M.T - t)) :
    HasDerivWithinAt (Iv M c e W t z β ω) (dIv M c e W t z β ω v) (Icc 0 (M.T - t)) v := by
  have hB := bbf_cont W t ω hω
  have hf : ContinuousOn (fun u => πp M c W t z β u ω * (z - M.r)) (Icc t M.T) :=
    ((pi_cont hc W z t β ω hω).mono (Icc_subset_Icc ht.1 le_rfl)).mul continuousOn_const
  have h1 := (ftc_right ht.2 hf (mapsT hc ht hg hω hv)).comp v
    ((hasDerivWithinAt_id v (Icc 0 (M.T - t))).const_add t) (mapsT hc ht hg hω)
  have i2 : Continuous fun u => e.p' u * shiftBM W t u.toNNReal ω := hg.cp.mul hB
  have i3 : Continuous fun u => e.q' u * shiftBM W t u.toNNReal ω ^ 2 := hg.cq.mul (hB.pow 2)
  have kq : Continuous e.q := continuous_iff_continuousAt.2 fun u => (hg.hq u).continuousAt
  have h2 := intervalIntegral.integral_hasDerivAt_right (i2.intervalIntegrable 0 v)
    (i2.stronglyMeasurableAtFilter _ _) i2.continuousAt
  have h3 := intervalIntegral.integral_hasDerivAt_right (i3.intervalIntegrable 0 v)
    (i3.stronglyMeasurableAtFilter _ _) i3.continuousAt
  have h4 := intervalIntegral.integral_hasDerivAt_right (kq.intervalIntegrable 0 v)
    (kq.stronglyMeasurableAtFilter _ _) kq.continuousAt
  have h := (h1.sub ((h2.add (h3.const_mul (1 / 2))).hasDerivWithinAt)).sub
    ((h4.const_mul (1 / 2)).hasDerivWithinAt)
  refine h.congr_deriv ?_
  simp only [dIv, πp, mul_one]

lemma hd_Rv {v : ℝ} (hv : v ∈ Icc 0 (M.T - t)) :
    HasDerivWithinAt (Rv M c e W t z β x ω) (dRv M c e W t z β x ω v) (Icc 0 (M.T - t)) v := by
  have hpc : Continuous e.p := continuous_iff_continuousAt.2 fun u => (hg.hp u).continuousAt
  have hqc : Continuous e.q := continuous_iff_continuousAt.2 fun u => (hg.hq u).continuousAt
  have hY := (YY_deriv (z := z) (β := β) (x := x) (τ := M.T - t) hc ht hpc hg.cp hqc hg.cq hω
    (t + v) (mapsT hc ht hg hω hv)).comp v
    ((hasDerivWithinAt_id v (Icc 0 (M.T - t))).const_add t) (mapsT hc ht hg hω)
  have hE := (hd_Ev (M := M) (t := t) v).hasDerivWithinAt (s := Icc 0 (M.T - t))
  have hI := hd_Iv hc ht hg hω hv
  have h := ((hE.const_mul (-M.k)).mul hI).sub ((hE.const_mul (M.k * M.r)).mul hY)
  refine h.congr_deriv ?_
  simp only [dRv, Yv, Gv, mul_one, Function.comp_apply]; ring

lemma hd_Dv {v : ℝ} (hv : v ∈ Icc 0 (M.T - t)) :
    HasDerivWithinAt (Dv M c e W t z β x ω)
      (dc0 M e t z β x v + dRv M c e W t z β x ω v + Jv M e W t z β ω v) (Icc 0 (M.T - t)) v := by
  have hB := B_cont (t := t) W ω hω
  obtain ⟨ka, kda, kb, kdb⟩ := cont_all hg
  have hJ : Continuous (Jv M e W t z β ω) := by
    unfold Jv; fun_prop
  have hint := intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable 0 v)
    (hJ.stronglyMeasurableAtFilter _ _) hJ.continuousAt
  exact (((hd_c0 hg v).hasDerivWithinAt).add (hd_Rv hc ht hg hω hv)).add hint.hasDerivWithinAt

end Rem

section Ident

variable {Ω : Type*} [MeasurableSpace Ω]
variable {M : Model} {c : Coeffs} {e : Ext} {W : ℝ≥0 → Ω → ℝ} {t z β x : ℝ} {ω : Ω}

lemma gv_eq {v : ℝ} (hv : v ∈ Icc 0 (M.T - t)) :
    Gv M c e W t z β x ω v = x + (∫ u in t..(t + v), πp M c W t z β u ω * (z - M.r))
      + (e.p v * shiftBM W t v.toNNReal ω + 1 / 2 * e.q v * shiftBM W t v.toNNReal ω ^ 2)
      - ((∫ u in (0 : ℝ)..v, e.p' u * shiftBM W t u.toNNReal ω)
        + 1 / 2 * ∫ u in (0 : ℝ)..v, e.q' u * shiftBM W t u.toNNReal ω ^ 2)
      - 1 / 2 * ∫ u in (0 : ℝ)..v, e.q u := by
  have e1 : (((t + v - t).toNNReal : ℝ≥0) : ℝ) = v := by
    rw [add_sub_cancel_left, Real.coe_toNNReal _ hv.1]
  have e2 : min v (M.T - t) = v := min_eq_left hv.2
  simp only [Gv, GG, JR, e1, e2]; ring

lemma beta_eq (ht : 0 ≤ t) {v : ℝ} (hv : 0 ≤ v) :
    betaZ M W z t β (t + v) ω = M.ζ (t + v) * (β / M.ζ t + z * v / M.σ ^ 2)
      + M.ζ (t + v) / M.σ * shiftBM W t v.toNNReal ω := by
  unfold betaZ
  rw [W_diff W ht (by linarith : t ≤ t + v) ω, add_sub_cancel_left]
  ring

lemma alg (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hg : e.Good M c t z β)
    (P : Measure Ω) [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
    {v : ℝ} (hv : v ∈ Icc 0 (M.T - t)) :
    dc0 M e t z β x v + dRv M c e W t z β x ω v + Jv M e W t z β ω v = 0 := by
  have hs : t + v ∈ Icc 0 M.T := ⟨by linarith [ht.1, hv.1], by linarith [hv.2]⟩
  have hσ := M.hσ.ne'
  obtain ⟨θa, hθa⟩ : ∃ θ, aa M e t z β v + bq M e t v * Bv W t ω v = θ := ⟨_, rfl⟩
  set y := M.ζ (t + v) * (β / M.ζ t + z * v / M.σ ^ 2)
      + M.ζ (t + v) / M.σ * shiftBM W t v.toNNReal ω with hy
  have hθ : θa = M.ζ (t + v) / M.σ * (c.m₁ (t + v) * y + c.m₂ (t + v) * z + c.m₄ (t + v))
      - M.k * M.σ * Real.exp (M.r * (M.T - (t + v))) * (AA M c (t + v) * (y - M.r)) := by
    rw [← hθa]
    simp only [aa, bq, mu, ka, Ev, Bv, hg.e1 hs, hg.e2 hs, hg.e4 hs, hg.ez hs, hg.ep hv,
      hg.eq hv, PP, QQ, hy]
    field_simp
    ring
  have hj := hjb_res hc P W hW hs z y
  rw [ftime_eq] at hj
  have hJ : Jv M e W t z β ω v = daa M e t z β v * Bv W t ω v + 1 / 2 * dbq M e t v * Bv W t ω v ^ 2
      + 1 / 2 * bq M e t v + 1 / 2 * θa ^ 2 := by
    rw [← hθa]; rfl
  rw [hJ]
  simp only [dRv, gv_eq hv]
  simp only [dc0, dF0, daa, dbq, bq, dIv, Iv, πp, piStar_eq, beta_eq ht.1 hv.1, mu, dmu, ka, dka,
    dEv, Ev, Bv, hg.e1 hs, hg.e2 hs, hg.e4 hs, hg.f1 hs, hg.f2 hs, hg.f3 hs, hg.f4 hs, hg.f5 hs,
    hg.f6 hs, hg.ez hs, hg.fz hs]
  linear_combination hj + (1 / 2) * (θa + (M.ζ (t + v) / M.σ * (c.m₁ (t + v) * y
      + c.m₂ (t + v) * z + c.m₄ (t + v))
      - M.k * M.σ * Real.exp (M.r * (M.T - (t + v))) * (AA M c (t + v) * (y - M.r)))) * hθ

end Ident

section Main

variable {Ω : Type*} [MeasurableSpace Ω]
variable {M : Model} {c : Coeffs} {e : Ext} {W : ℝ≥0 → Ω → ℝ} {t z β x : ℝ} {ω : Ω}

lemma identA (ht : t ∈ Icc 0 M.T) (hg : e.Good M c t z β) {v : ℝ} (hv : v ∈ Icc 0 (M.T - t)) :
    -M.k * Real.exp (M.r * (M.T - (t + v))) * XX M c W t z β x (M.T - t) e.p e.p' e.q e.q' (t + v) ω
      + fz c z (t + v) (betaZ M W z t β (t + v) ω)
      = c0 M e t z β x v + aa M e t z β v * Bv W t ω v + 1 / 2 * bq M e t v * Bv W t ω v ^ 2
        + Rv M c e W t z β x ω v := by
  have hs : t + v ∈ Icc 0 M.T := ⟨by linarith [ht.1, hv.1], by linarith [hv.2]⟩
  have hX : XX M c W t z β x (M.T - t) e.p e.p' e.q e.q' (t + v) ω
      = Gv M c e W t z β x ω v + M.r * Yv M c e W t z β x ω v := rfl
  rw [hX, gv_eq hv, beta_eq ht.1 hv.1]
  simp only [c0, F0, aa, bq, Rv, Iv, mu, ka, Ev, Bv, fz, hg.e1 hs, hg.e2 hs, hg.e3 hs, hg.e4 hs,
    hg.e5 hs, hg.e6 hs, hg.ez hs]
  ring

lemma D_const (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hg : e.Good M c t z β)
    (P : Measure Ω) [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
    (hω : Continuous fun s => W s ω) {v : ℝ} (hv : v ∈ Icc 0 (M.T - t)) :
    Dv M c e W t z β x ω v = Dv M c e W t z β x ω 0 := by
  have h := ftc_icc (g := Dv M c e W t z β x ω) (g' := fun _ => (0 : ℝ)) continuousOn_const
    (fun s hs => (hd_Dv hc ht hg hω hs).congr_deriv (alg hc ht hg P hW hs)) hv
  simp only [intervalIntegral.integral_zero] at h
  linarith

lemma B_zero : Bv W t ω 0 = 0 := by simp [Bv, shiftBM]

/-- The pathwise identification of Step 1: along the explicit wealth, the logarithm of
`-k g^z` equals its initial value plus the exponent of the stochastic exponential. -/
lemma path_main (hc : SolvesODE510 M c) (ht : t ∈ Icc 0 M.T) (hg : e.Good M c t z β)
    (P : Measure Ω) [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
    (hω : Continuous fun s => W s ω) {v : ℝ} (hv : v ∈ Icc 0 (M.T - t)) :
    -M.k * Real.exp (M.r * (M.T - (t + v))) * XX M c W t z β x (M.T - t) e.p e.p' e.q e.q' (t + v) ω
      + fz c z (t + v) (betaZ M W z t β (t + v) ω)
      = (-M.k * Real.exp (M.r * (M.T - t)) * x + fz c z t β)
        + ((aa M e t z β v * shiftBM W t v.toNNReal ω
            + 1 / 2 * bq M e t v * shiftBM W t v.toNNReal ω ^ 2)
          - ∫ u in (0 : ℝ)..v, (daa M e t z β u * shiftBM W t u.toNNReal ω
            + 1 / 2 * dbq M e t u * shiftBM W t u.toNNReal ω ^ 2 + 1 / 2 * bq M e t u
            + 1 / 2 * (aa M e t z β u + bq M e t u * shiftBM W t u.toNNReal ω) ^ 2)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (M.T - t) := ⟨le_rfl, by linarith [ht.2]⟩
  have hD := D_const hc ht hg P hW hω (x := x) hv
  have hA := identA (W := W) (x := x) (ω := ω) ht hg hv
  rw [hA]
  simp only [Dv] at hD
  have hzt : M.ζ t ≠ 0 := (zeta_pos M ht.1).ne'
  have hc00 : c0 M e t z β x 0 = -M.k * Real.exp (M.r * (M.T - t)) * x + fz c z t β := by
    simp only [c0, F0, Ev, mu, fz, add_zero, hg.e1 ht, hg.e2 ht, hg.e3 ht, hg.e4 ht, hg.e5 ht,
      hg.e6 ht, hg.ez ht, mul_zero, zero_div]
    field_simp
  have hR0 : Rv M c e W t z β x ω 0 = 0 := by
    simp [Rv, Iv, Yv, YY]
  rw [hR0, intervalIntegral.integral_same, add_zero, add_zero] at hD
  rw [← hc00]
  simp only [Jv, Bv] at hD ⊢
  linear_combination hD

/-- Transfer of the martingale property along a.s. equalities with a constant factor. -/
lemma mart_transfer {P : Measure Ω} {ℱ : ℝ≥0 → MeasurableSpace Ω} {Y Y' : ℝ → Ω → ℝ}
    {t₀ T₁ : ℝ} (K : ℝ) (hY : IsMartingaleOn P ℱ Y t₀ T₁)
    (h : ∀ s ∈ Icc t₀ T₁, Y' s =ᵐ[P] fun ω => K * Y s ω) : IsMartingaleOn P ℱ Y' t₀ T₁ := by
  obtain ⟨h1, h2⟩ := hY
  refine ⟨fun s hs => ⟨((h1 s hs).1.const_mul K).congr (h s hs).symm,
    ((h1 s hs).2.const_mul K).congr (h s hs).symm⟩, ?_⟩
  intro s s' hs hss' hs' A hA
  have hsI : s ∈ Icc t₀ T₁ := ⟨hs, hss'.trans hs'⟩
  have hs'I : s' ∈ Icc t₀ T₁ := ⟨hs.trans hss', hs'⟩
  rw [integral_congr_ae (ae_restrict_of_ae (h s' hs'I)),
    integral_congr_ae (ae_restrict_of_ae (h s hsI)), integral_const_mul, integral_const_mul,
    h2 s s' hs hss' hs' A hA]

end Main

theorem step_1_core (M : Model) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    (z t₀ x β : ℝ) (ht₀ : t₀ ∈ Icc 0 M.T) (X : ℝ → Ω → ℝ)
    (hX : IsInsideWealth M P W (piStar M c) z t₀ x β X) :
    IsMartingaleOn P (shiftFiltration W t₀)
      (fun s ω => gz M c z s (X s ω) (betaZ M W z t₀ β s ω)) t₀ M.T := by
  obtain ⟨e, hg⟩ := ext_exists hc ht₀ z β
  have hXX := XX_inside M c hc P W hW z ht₀ x β e.p e.p' e.q e.q' hg.hp hg.cp hg.hq hg.cq
    hg.ep hg.eq
  have huniq := pi_unique M c hc P W hW z ht₀ x β X _ hX hXX
  obtain ⟨-, kda, -, kdb⟩ := cont_all hg
  have hmart := lemma_C_3_affine P W hW t₀ (M.T - t₀) ht₀.1 (aa M e t₀ z β) (daa M e t₀ z β)
    (bq M e t₀) (dbq M e t₀) (hd_aa hg) (hd_bq hg) kda kdb
  rw [show t₀ + (M.T - t₀) = M.T by ring] at hmart
  refine mart_transfer (-(1 / M.k) * Real.exp (-M.k * Real.exp (M.r * (M.T - t₀)) * x
    + fz c z t₀ β)) hmart ?_
  intro s hs
  filter_upwards [huniq, hW.cont] with ω hω hcont
  have hv : s - t₀ ∈ Icc 0 (M.T - t₀) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hp := path_main hc ht₀ hg P hW hcont (x := x) hv
  rw [show t₀ + (s - t₀) = s by ring] at hp
  rw [hω s hs]
  unfold gz
  rw [hp, Real.exp_add]
  ring

theorem step_1_martingale' (M : Model) (a : ℝ) (_ha : IsAlphaStar M a)
    (_hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    (z t₀ x β : ℝ) (ht₀ : t₀ ∈ Icc 0 M.T) (X : ℝ → Ω → ℝ)
    (hX : IsInsideWealth M P W (piStar M c) z t₀ x β X) :
    IsMartingaleOn P (shiftFiltration W t₀)
      (fun s ω => gz M c z s (X s ω) (betaZ M W z t₀ β s ω)) t₀ M.T :=
  step_1_core M c hc P W hW z t₀ x β ht₀ X hX

end St1



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace VS

open SmoothAmbEq.Gaussian PiI

variable {Ω : Type*} [MeasurableSpace Ω]

lemma XX_start (M : Model) (c : Coeffs) (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (z β x τ : ℝ) (hτ : 0 ≤ τ)
    (p p' q q' : ℝ → ℝ) (ω : Ω) : XX M c W t z β x τ p p' q q' t ω = x := by
  simp [XX, GG, YY, JR, shiftBM, min_eq_left hτ]

lemma betaZ_start (M : Model) (W : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (z β : ℝ) (ω : Ω) :
    betaZ M W z t β t ω = β := by
  have h := (zeta_pos M ht).ne'
  simp only [betaZ, sub_self, mul_zero, zero_div, add_zero]
  field_simp

lemma gz_terminal (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (z x β : ℝ) :
    gz M c z M.T x β = M.U x := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6⟩ := hc
  simp [gz, fz, Model.U, h1, h2, h3, h4, h5, h6]

/-- The value of `π*` (Theorem 4.5, second assertion, via Step 1 and (5.15)). -/
theorem value_star (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z t x β : ℝ)
    (ht : t ∈ Icc 0 M.T) :
    Integrable (fun ω => M.U (insideWealth M P W (piStar M c) z t x β M.T ω)) P ∧
      insideValue M P W (piStar M c) z t x β = gz M c z t x β := by
  set X := insideWealth M P W (piStar M c) z t x β with hXdef
  have hX : IsInsideWealth M P W (piStar M c) z t x β X :=
    Classical.epsilon_spec (pi_exists M c hc P W hW z ht x β)
  obtain ⟨hint, hmart⟩ := St1.step_1_core M c hc P W hW z t x β ht X hX
  have hT : M.T ∈ Icc t M.T := ⟨ht.2, le_rfl⟩
  have hU : (fun ω => M.U (X M.T ω)) =
      fun ω => gz M c z M.T (X M.T ω) (betaZ M W z t β M.T ω) := by
    funext ω; rw [gz_terminal M c hc]
  refine ⟨hU ▸ (hint M.T hT).1, ?_⟩
  have h := hmart t M.T le_rfl ht.2 le_rfl univ MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  obtain ⟨p, p', q, q', hp, hp', hq, hq', hpe, hqe⟩ := extensions hc ht z β
  have hXX := XX_inside M c hc P W hW z ht x β p p' q q' hp hp' hq hq' hpe hqe
  have hu := pi_unique M c hc P W hW z ht x β X _ hX hXX
  have hae : (fun ω => gz M c z t (X t ω) (betaZ M W z t β t ω)) =ᵐ[P] fun _ => gz M c z t x β := by
    filter_upwards [hu] with ω hω
    rw [hω t ⟨le_rfl, ht.2⟩, XX_start M c W z β x _ (sub_nonneg.2 ht.2), betaZ_start M W ht.1]
  unfold insideValue
  rw [← hXdef, hU, h, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Gaussian integrability of `exp(a z² + b z)` when `2 a v < 1`. -/
lemma integrable_exp_quad (μ a b : ℝ) (v : ℝ≥0) (h : 2 * a * v < 1) :
    Integrable (fun z => Real.exp (a * z ^ 2 + b * z)) (gaussianReal μ v) := by
  have h1 := ((lemma_C_2 μ a b v).1 h).1
  refine (lintegral_ofReal_ne_top_iff_integrable (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z => (Real.exp_pos _).le)).1 ?_
  rw [h1]; exact ENNReal.ofReal_ne_top

lemma integrable_quad (μ c₀ c₁ c₂ : ℝ) (v : ℝ≥0) :
    Integrable (fun z => c₀ + c₁ * z + c₂ * z ^ 2) (gaussianReal μ v) := by
  have h1 : Integrable (fun z : ℝ => z) (gaussianReal μ v) := by
    have := (memLp_id_gaussianReal (μ := μ) (v := v) 1)
    exact memLp_one_iff_integrable.1 (by exact_mod_cast this)
  have h2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal μ v) :=
    (memLp_id_gaussianReal (μ := μ) (v := v) 2).integrable_sq
  exact ((integrable_const c₀).add (h1.const_mul c₁)).add (h2.const_mul c₂)

/-- `J(t, x, β, π*)` is finite. -/
theorem finite_J_star (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t x β : ℝ)
    (ht : t ∈ Icc 0 M.T) : HasFiniteJ M P W (piStar M c) t x β := by
  refine ⟨fun z => (value_star M c hc P W hW z t x β ht).1, ?_⟩
  have hv : (fun z => M.φ (insideValue M P W (piStar M c) z t x β)) =
      fun z => M.φ (gz M c z t x β) := by
    funext z; rw [(value_star M c hc P W hW z t x β ht).2]
  rw [hv]
  have hk := M.hk
  set E := Real.exp (M.r * (M.T - t))
  -- `-g^z = (1/k) exp(L z)` with `L` quadratic in `z`
  have hneg : ∀ z, -gz M c z t x β = (1 / M.k) * Real.exp (-M.k * E * x + fz c z t β) := by
    intro z; simp [gz, E]
  have hz := zeta_pos M ht.1
  unfold SmoothAmbEq.Gaussian.posterior
  have hv' : ((M.ζ t).toNNReal : ℝ) = M.ζ t := Real.coe_toNNReal _ hz.le
  by_cases hα : M.α = 0
  · have e : (fun z => M.φ (gz M c z t x β)) = fun z =>
        (Real.log M.k + M.k * E * x - (1 / 2 * c.m₁ t * β ^ 2 + c.m₄ t * β + c.m₆ t))
          + (-(c.m₂ t * β) - c.m₅ t) * z + (-(1 / 2 * c.m₃ t)) * z ^ 2 := by
      funext z
      simp only [Model.φ, hα, if_true, hneg, fz]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
      ring
    rw [e]; exact integrable_quad _ _ _ _ _
  · have e : (fun z => M.φ (gz M c z t x β)) = fun z =>
        (-(1 / M.α) * (1 / M.k) ^ M.α * Real.exp (M.α * (-M.k * E * x
          + 1 / 2 * c.m₁ t * β ^ 2 + c.m₄ t * β + c.m₆ t))) *
          Real.exp (M.α * (1 / 2 * c.m₃ t) * z ^ 2 + M.α * (c.m₂ t * β + c.m₅ t) * z) := by
      funext z
      simp only [Model.φ, hα, if_false, hneg]
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
        mul_assoc, ← Real.exp_add]
      simp only [fz]
      ring_nf
    rw [e]
    refine Integrable.const_mul (integrable_exp_quad _ _ _ _ ?_) _
    rw [hv']
    have hD := hc.1 t ht
    have h1 : M.α * c.m₃ t * M.ζ t < 1 := by
      have := mul_lt_mul_of_pos_right hD hz
      rw [sub_mul, inv_mul_cancel₀ hz.ne'] at this
      linarith
    linarith

end VS



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (c : Coeffs) (hc : SolvesODE510 M c) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ)
    (hW : IsBrownianReal W P) (z t x β : ℝ) (ht : t ∈ Icc 0 M.T) :
    Integrable (fun ω => M.U (insideWealth M P W (piStar M c) z t x β M.T ω)) P ∧
      insideValue M P W (piStar M c) z t x β = gz M c z t x β :=
  VS.value_star M c hc P W hW z t x β ht

