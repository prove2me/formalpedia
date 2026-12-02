-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.brownian_exp_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:08:16.704998+00:00
-- url     : https://prove2.me/submissions/f2d89fe5-8349-40ad-9bb7-877539e1093d

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Theorems.hex_ce.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_C_2


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Interval

namespace S3Meas

/-- dyadic grid point above `s` inside `[a, b]` -/
noncomputable def qn (a b : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  min b (a + (⌈(s - a) * 2 ^ n⌉₊ : ℝ) / 2 ^ n)

lemma qn_mem {a b : ℝ} (hab : a ≤ b) (n : ℕ) (s : ℝ) : qn a b n s ∈ Icc a b := by
  unfold qn
  refine ⟨le_min hab ?_, min_le_left _ _⟩
  have : (0 : ℝ) ≤ (⌈(s - a) * 2 ^ n⌉₊ : ℝ) / 2 ^ n := by positivity
  linarith

lemma qn_tendsto {a b s : ℝ} (hs : s ∈ Icc a b) :
    Tendsto (fun n => qn a b n s) atTop (𝓝 s) := by
  have hlow : ∀ n, s ≤ qn a b n s := by
    intro n
    unfold qn
    refine le_min hs.2 ?_
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have := Nat.le_ceil ((s - a) * 2 ^ n)
    have : s - a ≤ (⌈(s - a) * 2 ^ n⌉₊ : ℝ) / 2 ^ n := by
      rw [le_div_iff₀ h2]; exact this
    linarith
  have hup : ∀ n, qn a b n s ≤ s + (1 / 2) ^ n := by
    intro n
    unfold qn
    refine (min_le_right _ _).trans ?_
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hsa : 0 ≤ (s - a) * 2 ^ n := mul_nonneg (by linarith [hs.1]) h2.le
    have := Nat.ceil_lt_add_one hsa
    have : (⌈(s - a) * 2 ^ n⌉₊ : ℝ) / 2 ^ n ≤ s - a + (1 / 2) ^ n := by
      rw [div_le_iff₀ h2, add_mul, one_div_pow, one_div_mul_cancel h2.ne']
      linarith
    linarith
  have hlim : Tendsto (fun n : ℕ => s + (1 / 2 : ℝ) ^ n) atTop (𝓝 s) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_add s
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup

/-- A process with a.e. continuous paths on `[a, b]` and a.e.-measurable time slices is jointly
a.e.-measurable on `Ω × S` for `S ⊆ [a, b]`. -/
lemma joint_aem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (Y : ℝ → Ω → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hY : ∀ s ∈ Icc a b, AEMeasurable (Y s) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Icc a b))
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Icc a b) (μ : Measure ℝ) [SFinite μ] :
    AEMeasurable (fun q : Ω × ℝ => Y q.2 q.1) (P.prod (μ.restrict S)) := by
  have hFm : ∀ (n k : ℕ), AEMeasurable (Y (min b (a + (k : ℝ) / 2 ^ n))) P := by
    intro n k
    refine hY _ ⟨le_min hab ?_, min_le_left _ _⟩
    have : (0 : ℝ) ≤ (k : ℝ) / 2 ^ n := by positivity
    linarith
  choose g hgm hgae using hFm
  have hae : ∀ᵐ ω ∂P, ∀ (n k : ℕ), Y (min b (a + (k : ℝ) / 2 ^ n)) ω = g n k ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    exact hgae n k
  have happrox : ∀ n, AEMeasurable (fun q : Ω × ℝ => Y (qn a b n q.2) q.1)
      (P.prod (μ.restrict S)) := by
    intro n
    have h1 : Measurable (fun p : Ω × ℕ => g n p.2 p.1) :=
      measurable_from_prod_countable_left (fun k => hgm n k)
    have h2 : Measurable (fun q : Ω × ℝ => (q.1, ⌈(q.2 - a) * 2 ^ n⌉₊)) := by
      refine measurable_fst.prodMk ?_
      exact Nat.measurable_ceil.comp ((measurable_snd.sub_const a).mul_const _)
    have h3 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ.restrict S)).ae hae
    refine ⟨fun q => g n (⌈(q.2 - a) * 2 ^ n⌉₊) q.1, h1.comp h2, ?_⟩
    filter_upwards [h3] with q hq
    exact hq n _
  refine aemeasurable_of_tendsto_metrizable_ae' happrox ?_
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ.restrict S)).ae hcont
  have h2 : ∀ᵐ q ∂(P.prod (μ.restrict S)), q.2 ∈ S :=
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := μ.restrict S)).ae (ae_restrict_mem hSm)
  filter_upwards [h1, h2] with q hq1 hq2
  have hs := hS hq2
  have hcw : ContinuousWithinAt (fun s => Y s q.1) (Icc a b) q.2 := hq1 q.2 hs
  have ht : Tendsto (fun n => qn a b n q.2) atTop (𝓝[Icc a b] q.2) :=
    tendsto_nhdsWithin_iff.mpr ⟨qn_tendsto hs, Eventually.of_forall fun n => qn_mem hab n q.2⟩
  exact hcw.tendsto.comp ht

/-- Jensen/Cauchy–Schwarz for the time average, valid for every function. -/
lemma sq_avg_le (G : ℝ → ℝ) {t h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (((1 / h) * ∫ s in t..t + h, G s) ^ 2) ≤
      ENNReal.ofReal (1 / h) * ∫⁻ s in Ioc t (t + h), ENNReal.ofReal (G s ^ 2) := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  set S := Ioc t (t + h) with hS
  have hvol : volume S = ENNReal.ofReal h := by rw [hS, Real.volume_Ioc]; congr 1; ring
  by_cases hi : IntegrableOn G S
  swap
  · rw [integral_undef hi]; simp
  by_cases hfin : ∫⁻ s in S, ENNReal.ofReal (G s ^ 2) = ∞
  · rw [hfin, ENNReal.mul_top (by simp [hh])]; exact le_top
  have hi2 : IntegrableOn (fun s => G s ^ 2) S := by
    refine ⟨hi.aestronglyMeasurable.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have : (fun s => ‖G s ^ 2‖ₑ) = fun s => ENNReal.ofReal (G s ^ 2) := by
      funext s; rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [this]; exact lt_top_iff_ne_top.mpr hfin
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun s => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set A := ∫ s in S, G s with hA
  set B := ∫ s in S, G s ^ 2 with hB
  set c := A / h with hcdef
  have hpos : 0 ≤ ∫ s in S, (G s - c) ^ 2 := setIntegral_nonneg measurableSet_Ioc
    (fun s _ => sq_nonneg _)
  have hexp : ∫ s in S, (G s - c) ^ 2 = B - 2 * c * A + c ^ 2 * h := by
    have e : (fun s => (G s - c) ^ 2) = fun s => (G s ^ 2 - 2 * c * G s) + c ^ 2 := by
      funext s; ring
    have hs1 : IntegrableOn (fun s => G s ^ 2 - 2 * c * G s) S := hi2.sub (hi.const_mul _)
    have hs2 : IntegrableOn (fun s => 2 * c * G s) S := hi.const_mul _
    rw [e, integral_add hs1 (integrable_const _), integral_sub hi2 hs2, integral_const_mul,
      setIntegral_const]
    rw [Measure.real, hvol, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
    ring
  rw [hexp] at hpos
  have hc : c * h = A := by rw [hcdef]; field_simp
  have : A ^ 2 / h ≤ B := by
    have e : B - 2 * c * A + c ^ 2 * h = B - A ^ 2 / h := by
      rw [← hc]; field_simp; ring
    linarith
  calc (1 / h * A) ^ 2 = (A ^ 2 / h) / h := by field_simp
    _ ≤ B / h := div_le_div_of_nonneg_right this hh.le
    _ = 1 / h * B := by ring

end S3Meas

namespace S3Meas

/-- Tonelli + Jensen: an `L²` bound for the time averages. -/
lemma L2_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ℝ → ℝ) (Mj : ℝ → Ω → ℝ≥0∞) {t h B : ℝ} (hh : 0 < h)
    (hM : AEMeasurable (fun q : Ω × ℝ => Mj q.2 q.1) (P.prod (volume.restrict (Ioc t (t + h)))))
    (hle : ∀ ω, ∀ s ∈ Ioc t (t + h), ENNReal.ofReal (G ω s ^ 2) ≤ Mj s ω)
    (hpt : ∀ s ∈ Ioc t (t + h), ∫⁻ ω, Mj s ω ∂P ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (((1 / h) * ∫ s in t..t + h, G ω s) ^ 2) ∂P ≤ ENNReal.ofReal B := by
  have hS : MeasurableSet (Ioc t (t + h)) := measurableSet_Ioc
  calc ∫⁻ ω, ENNReal.ofReal (((1 / h) * ∫ s in t..t + h, G ω s) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (1 / h) * (∫⁻ s in Ioc t (t + h), Mj s ω) ∂P := by
        refine lintegral_mono fun ω => (sq_avg_le (G ω) hh).trans ?_
        exact mul_le_mul_of_nonneg_left (setLIntegral_mono' hS (fun s hs => hle ω s hs)) (zero_le)
    _ = ENNReal.ofReal (1 / h) * ∫⁻ s in Ioc t (t + h), ∫⁻ ω, Mj s ω ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_lintegral_swap (f := fun ω s => Mj s ω) hM
    _ ≤ ENNReal.ofReal (1 / h) * ∫⁻ s in Ioc t (t + h), ENNReal.ofReal B := by
        exact mul_le_mul_of_nonneg_left (setLIntegral_mono' hS hpt) (zero_le)
    _ = ENNReal.ofReal B := by
        rw [setLIntegral_const, Real.volume_Ioc, ← mul_assoc, mul_comm (ENNReal.ofReal (1 / h)),
          mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : 1 / h * (t + h - t) = 1 := by field_simp; ring
        rw [this, ENNReal.ofReal_one, mul_one]

/-- A family bounded in `L²` is uniformly integrable. -/
lemma ui_of_L2 {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ι → Ω → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) P) {B : ℝ} (hB : 0 ≤ B)
    (h2 : ∀ i, ∫⁻ ω, ENNReal.ofReal (f i ω ^ 2) ∂P ≤ ENNReal.ofReal B) :
    UniformIntegrable f 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε => ?_
  set C : ℝ := B / ε + 1 with hC
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨⟨C, hC0.le⟩, fun i => ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hpt : ∀ ω, ‖({ x | (⟨C, hC0.le⟩ : ℝ≥0) ≤ ‖f i x‖₊ }.indicator (f i)) ω‖ₑ ≤
      ENNReal.ofReal (1 / C) * ENNReal.ofReal (f i ω ^ 2) := by
    intro ω
    by_cases hω : ω ∈ { x | (⟨C, hC0.le⟩ : ℝ≥0) ≤ ‖f i x‖₊ }
    · rw [Set.indicator_of_mem hω, ← ENNReal.ofReal_mul (by positivity),
        Real.enorm_eq_ofReal_abs]
      apply ENNReal.ofReal_le_ofReal
      have h1 : C ≤ |f i ω| := by
        have h1' : ((⟨C, hC0.le⟩ : ℝ≥0) : ℝ) ≤ (‖f i ω‖₊ : ℝ) := hω
        simpa [coe_nnnorm, Real.norm_eq_abs] using h1'
      rw [← sq_abs (f i ω), div_mul_eq_mul_div, one_mul, le_div_iff₀ hC0]
      nlinarith [abs_nonneg (f i ω)]
    · rw [Set.indicator_of_notMem hω]; simp
  calc ∫⁻ ω, ‖({ x | (⟨C, hC0.le⟩ : ℝ≥0) ≤ ‖f i x‖₊ }.indicator (f i)) ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (1 / C) * ENNReal.ofReal (f i ω ^ 2) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / C) * ∫⁻ ω, ENNReal.ofReal (f i ω ^ 2) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / C) * ENNReal.ofReal B := by gcongr; exact h2 i
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC0, hC, mul_add, mul_div_cancel₀ _ hε.ne']
        linarith

end S3Meas



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace BrExp

theorem br_exp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t₀ : ℝ≥0) (c h : ℝ) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (hsmall : 2 * c * h ^ 2 < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ u in (0 : ℝ)..h, (W (t₀ + u.toNNReal) ω - W t₀ ω) ^ 2)) ∂P
      ≤ ENNReal.ofReal (1 / (1 - 2 * c * h ^ 2)) := by
  rcases eq_or_lt_of_le hh with h0 | hpos
  · subst h0; simp
  set B : ℝ → Ω → ℝ := fun u ω => W (t₀ + u.toNNReal) ω - W t₀ ω with hB
  have hBc : ∀ᵐ ω ∂P, Continuous (fun u => B u ω) := by
    filter_upwards [hW.cont] with ω hω
    exact (hω.comp (continuous_const.add continuous_real_toNNReal)).sub continuous_const
  have hBm : ∀ u, AEMeasurable (B u) P := fun u =>
    (hW.toIsPreBrownianReal.aemeasurable _).sub (hW.toIsPreBrownianReal.aemeasurable _)
  have hlaw : ∀ u, 0 ≤ u → HasLaw (B u) (gaussianReal 0 u.toNNReal) P := by
    intro u hu
    have := hW.toIsPreBrownianReal.hasLaw_sub (t₀ + u.toNNReal) t₀
    have e : nndist ((t₀ + u.toNNReal : ℝ≥0) : ℝ) (t₀ : ℝ) = u.toNNReal := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    convert this using 2 <;> first | rfl | exact e.symm
  set K := 1 / Real.sqrt (1 - 2 * c * h ^ 2) with hK
  have hpos2 : 0 < 1 - 2 * c * h ^ 2 := by linarith
  -- per-time bound
  have hEu : ∀ u ∈ Ioc 0 h,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * h * B u ω ^ 2)) ∂P ≤ ENNReal.ofReal K := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1.le
    have hlc := (hlaw u hu0).lintegral_comp
      (f := fun x => ENNReal.ofReal (Real.exp (c * h * x ^ 2))) (by fun_prop)
    rw [hlc]
    have hv : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ hu0
    have hlt : 2 * (c * h) * ((u.toNNReal : ℝ≥0) : ℝ) < 1 := by
      rw [hv]; nlinarith [hu.2, mul_nonneg hc hh]
    have hC2 := (SmoothAmbEq.Gaussian.lemma_C_2 0 (c * h) 0 u.toNNReal).1 hlt
    have e1 : (fun x : ℝ => ENNReal.ofReal (Real.exp (c * h * x ^ 2))) =
        fun x => ENNReal.ofReal (Real.exp (c * h * x ^ 2 + 0 * x)) := by
      funext x; simp
    rw [e1, hC2.1, hv]
    apply ENNReal.ofReal_le_ofReal
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, Real.exp_zero, mul_one, hK]
    have h1 : 1 - 2 * c * h ^ 2 ≤ 1 - 2 * (c * h) * u := by nlinarith [hu.2, mul_nonneg hc hh]
    have h2 : Real.sqrt (1 - 2 * c * h ^ 2) ≤ Real.sqrt (1 - 2 * (c * h) * u) := Real.sqrt_le_sqrt h1
    have h3 : 0 < Real.sqrt (1 - 2 * c * h ^ 2) := Real.sqrt_pos.2 hpos2
    exact one_div_le_one_div_of_le h3 h2
  -- pathwise Jensen
  have hJ : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (c * ∫ u in (0 : ℝ)..h, B u ω ^ 2)) ≤
      ENNReal.ofReal h⁻¹ * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (Real.exp (c * h * B u ω ^ 2)) := by
    filter_upwards [hBc] with ω hω
    have hf : Continuous (fun u => c * h * B u ω ^ 2) := by fun_prop
    have hint : IntegrableOn (fun u => c * h * B u ω ^ 2) (Ioc 0 h) volume :=
      (hf.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (Real.exp ∘ fun u => c * h * B u ω ^ 2) (Ioc 0 h) volume :=
      ((Real.continuous_exp.comp hf).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hvol : volume (Ioc (0 : ℝ) h) = ENNReal.ofReal h := by simp [Real.volume_Ioc]
    have hJ0 := convexOn_exp.map_set_average_le (μ := volume) (t := Ioc 0 h)
      (f := fun u => c * h * B u ω ^ 2) Real.continuous_exp.continuousOn isClosed_univ
      (by rw [hvol]; simpa using hpos) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
      (Eventually.of_forall (fun _ => mem_univ _)) hint hint2
    have hvr : volume.real (Ioc (0 : ℝ) h) = h := by
      simp only [Measure.real, hvol, ENNReal.toReal_ofReal hh]
    simp only [setAverage_eq, smul_eq_mul, hvr] at hJ0
    have hL : h⁻¹ * ∫ u in Ioc 0 h, c * h * B u ω ^ 2 = c * ∫ u in (0 : ℝ)..h, B u ω ^ 2 := by
      rw [intervalIntegral.integral_of_le hh, integral_const_mul]
      field_simp
    rw [hL] at hJ0
    calc ENNReal.ofReal (Real.exp (c * ∫ u in (0 : ℝ)..h, B u ω ^ 2))
        ≤ ENNReal.ofReal (h⁻¹ * ∫ u in Ioc 0 h, Real.exp (c * h * B u ω ^ 2)) :=
          ENNReal.ofReal_le_ofReal hJ0
      _ = ENNReal.ofReal h⁻¹ * ∫⁻ u in Ioc 0 h, ENNReal.ofReal (Real.exp (c * h * B u ω ^ 2)) := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
            (f := fun u => Real.exp (c * h * B u ω ^ 2)) hint2
            (Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  -- joint measurability and Tonelli
  have hjoint : AEMeasurable (fun q : Ω × ℝ => B q.2 q.1) (P.prod (volume.restrict (Ioc 0 h))) :=
    S3Meas.joint_aem P B hh (fun s _ => hBm s) (hBc.mono fun ω hω => hω.continuousOn)
      measurableSet_Ioc Ioc_subset_Icc_self volume
  have hjoint2 : AEMeasurable (Function.uncurry fun ω u =>
      ENNReal.ofReal (Real.exp (c * h * B u ω ^ 2))) (P.prod (volume.restrict (Ioc 0 h))) := by
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (c * h * x ^ 2))) := by fun_prop
    exact hm.comp_aemeasurable hjoint
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ u in (0 : ℝ)..h, B u ω ^ 2)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal h⁻¹ * (∫⁻ u in Ioc 0 h,
          ENNReal.ofReal (Real.exp (c * h * B u ω ^ 2))) ∂P := lintegral_mono_ae hJ
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ u in Ioc 0 h, (∫⁻ ω,
          ENNReal.ofReal (Real.exp (c * h * B u ω ^ 2)) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hjoint2]
    _ ≤ ENNReal.ofReal h⁻¹ * ∫⁻ u in Ioc 0 h, ENNReal.ofReal K := by
        exact mul_le_mul_of_nonneg_left (setLIntegral_mono measurable_const (fun u hu => hEu u hu))
          (by simp)
    _ = ENNReal.ofReal K := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    _ ≤ ENNReal.ofReal (1 / (1 - 2 * c * h ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hK]
        apply one_div_le_one_div_of_le hpos2
        have h1 : 1 - 2 * c * h ^ 2 ≤ 1 := by nlinarith [mul_nonneg hc (sq_nonneg h)]
        calc 1 - 2 * c * h ^ 2 = Real.sqrt (1 - 2 * c * h ^ 2) * Real.sqrt (1 - 2 * c * h ^ 2) :=
              (Real.mul_self_sqrt hpos2.le).symm
          _ ≤ Real.sqrt (1 - 2 * c * h ^ 2) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
              rw [Real.sqrt_le_one]; exact h1
          _ = Real.sqrt (1 - 2 * c * h ^ 2) := mul_one _

end BrExp


theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t₀ : ℝ≥0) (c h : ℝ) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (hsmall : 2 * c * h ^ 2 < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ u in (0 : ℝ)..h, (W (t₀ + u.toNNReal) ω - W t₀ ω) ^ 2)) ∂P
      ≤ ENNReal.ofReal (1 / (1 - 2 * c * h ^ 2)) :=
  BrExp.br_exp P W hW t₀ c h hc hh hsmall

