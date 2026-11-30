-- Prove2me | Definitions.hex_87.hex_c1.Def_DRSB_Girsanov
-- name    : DRSB_Girsanov
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:42:14.066152+00:00
-- url     : https://prove2.me/theorems/87c15479-a5e1-5f8a-9ec1-48a2d9664bd2
-- title:
--   Girsanov theorem for bounded integrands
-- statement:
--   Under $\mathbb Q=e^{I_T-\frac12\int_0^T\varphi^2a}\cdot\mathbb P$, the process $M-\int_0^{\cdot}\varphi a$ and its square minus $\int_0^\cdot a$ are martingales; $\mathbb Q$ is a probability measure.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_b4.hex_40.Def_DRSB_SICore
import Definitions.hex_4c.hex_a2.Def_DRSB_SILin
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRS
namespace MD
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
lemma girs_pm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => (f a, g a) := hf.prodMk hg
lemma girs_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (fun p : α × β => p.1) := measurable_fst
lemma girs_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (fun p : α × β => p.2) := measurable_snd
lemma girs_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (fun p : α × β => (p.2, p.1)) := measurable_swap
lemma girs_mkr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (b : β) :
    Measurable (fun a : α => (a, b)) := measurable_prodMk_right
lemma girs_ipr {α : Type*} [MeasurableSpace α] (ν : Measure ℝ) [SFinite ν] {f : α × ℝ → ℝ}
    (hf : StronglyMeasurable f) : StronglyMeasurable (fun x => ∫ y, f (x, y) ∂ν) :=
  hf.integral_prod_right'
lemma girs_pr_le (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) (u : ℝ) : D.pr (min u t) ≤ t := by
  have : D.pr (min u t) ≤ D.pr t := Set.monotone_projIcc _ (min_le_right _ _)
  simpa [MD.pr, Set.projIcc_val] using this
lemma girs_jm (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ} (hf : IsStronglyProgressive 𝓕 f)
    (t : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[@Prod.instMeasurableSpace ℝ Ω _ (𝓕 t)]
      (fun p : ℝ × Ω => f (D.pr (min p.1 t)) p.2) := by
  have h1 : Measurable (fun u : ℝ => D.pr (min u t)) :=
    (continuous_projIcc.comp (continuous_id.min continuous_const)).measurable
  have h2 : Measurable (fun u : ℝ => (⟨D.pr (min u t), D.girs_pr_le t u⟩ : Set.Iic t)) :=
    h1.subtype_mk
  have hmap : @Measurable (ℝ × Ω) (Set.Iic t × Ω) (@Prod.instMeasurableSpace ℝ Ω _ (𝓕 t))
      (@Prod.instMeasurableSpace (Set.Iic t) Ω _ (𝓕 t))
      (fun p : ℝ × Ω => ((⟨D.pr (min p.1 t), D.girs_pr_le t p.1⟩ : Set.Iic t), p.2)) := by
    exact @girs_pm (ℝ × Ω) (Set.Iic t) Ω (@Prod.instMeasurableSpace ℝ Ω _ (𝓕 t)) _ (𝓕 t) _ _
      (h2.comp (@girs_fst ℝ Ω _ (𝓕 t))) (@girs_snd ℝ Ω _ (𝓕 t))
  exact (hf t).comp_measurable hmap
lemma girs_sec (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ} (hf : IsStronglyProgressive 𝓕 f)
    (ω : Ω) : Measurable (fun u : ℝ => f (D.pr u) ω) := by
  have h := (D.girs_jm hf D.tT).measurable
  have h2 : Measurable (fun u : ℝ => f (D.pr (min u (D.tT : ℝ))) ω) :=
    h.comp (@girs_mkr ℝ Ω _ (𝓕 D.tT) ω)
  convert h2 using 2 with u
  congr 1
  rcases le_total u T with hu | hu
  · simp [MD.tT, hu]
  · simp only [MD.tT, min_eq_right hu]
    ext
    simp [MD.pr, Set.projIcc, hu, D.hT.le]
lemma girs_tint (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ} (hf : IsStronglyProgressive 𝓕 f)
    (t : Set.Icc (0 : ℝ) T) (s : ℝ) (hst : s ≤ t) :
    StronglyMeasurable[𝓕 t] (fun ω => ∫ u in s..(t : ℝ), f (D.pr u) ω) := by
  have h := D.girs_jm hf t
  have h' : StronglyMeasurable[@Prod.instMeasurableSpace Ω ℝ (𝓕 t) _]
      (fun p : Ω × ℝ => f (D.pr (min p.2 t)) p.1) :=
    h.comp_measurable (@girs_swap Ω ℝ (𝓕 t) _)
  have h3 : StronglyMeasurable[𝓕 t]
      (fun ω => ∫ y in Set.Ioc s t, f (D.pr (min y t)) ω) :=
    @girs_ipr Ω (𝓕 t) (volume.restrict (Set.Ioc s t)) _ _ h'
  convert h3 using 1
  funext ω
  rw [intervalIntegral.integral_of_le hst]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  simp only [min_eq_left hu.2]
lemma girs_ii (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ} (hf : IsStronglyProgressive 𝓕 f)
    (C : ℝ) (hC : ∀ s ω, |f s ω| ≤ C) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u => f (D.pr u) ω) volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun
    (D.girs_sec hf ω).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  simp only [Real.norm_eq_abs]
  exact (hC _ _).trans (le_abs_self _)
lemma girs_wl (r : Set.Icc (0 : ℝ) T) {Y : Ω → ℝ} (hY : Measurable Y)
    (hcei : ∀ G, MeasurableSet[𝓕 r] G → ∫⁻ ω in G, ENNReal.ofReal (Y ω) ∂Q = Q G)
    {ξ : Ω → ℝ≥0∞} (hξ : Measurable[𝓕 r] ξ) :
    ∫⁻ ω, ξ ω * ENNReal.ofReal (Y ω) ∂Q = ∫⁻ ω, ξ ω ∂Q := by
  have hm := 𝓕.le r
  have e1 : ∫⁻ ω, ξ ω * ENNReal.ofReal (Y ω) ∂Q
      = ∫⁻ ω, ξ ω ∂(Q.withDensity (fun ω => ENNReal.ofReal (Y ω))) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hY.ennreal_ofReal (hξ.mono hm le_rfl)]
    congr 1
    funext ω
    simp [mul_comm]
  have e2 : (Q.withDensity (fun ω => ENNReal.ofReal (Y ω))).trim hm = Q.trim hm := by
    refine @Measure.ext _ (𝓕 r) _ _ fun G hG => ?_
    rw [trim_measurableSet_eq hm hG, trim_measurableSet_eq hm hG, withDensity_apply _ (hm G hG),
      hcei G hG]
  rw [e1, ← lintegral_trim hm hξ, e2, lintegral_trim hm hξ]
lemma girs_wi (r : Set.Icc (0 : ℝ) T) {Y : Ω → ℝ} (hY : Measurable Y)
    (hY0 : ∀ ω, 0 ≤ Y ω)
    (hcei : ∀ G, MeasurableSet[𝓕 r] G → ∫⁻ ω in G, ENNReal.ofReal (Y ω) ∂Q = Q G)
    {ξ : Ω → ℝ} (hξm : StronglyMeasurable[𝓕 r] ξ) (hξi : Integrable ξ Q) :
    Integrable (fun ω => ξ ω * Y ω) Q ∧ ∫ ω, ξ ω * Y ω ∂Q = ∫ ω, ξ ω ∂Q := by
  have hξm' : StronglyMeasurable ξ := hξm.mono (𝓕.le r)
  have hint : Integrable (fun ω => ξ ω * Y ω) Q := by
    refine ⟨hξm'.aestronglyMeasurable.mul hY.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∫⁻ ω, ‖ξ ω * Y ω‖ₑ ∂Q = ∫⁻ ω, ‖ξ ω‖ₑ * ENNReal.ofReal (Y ω) ∂Q := by
      congr 1; funext ω; rw [enorm_mul, Real.enorm_eq_ofReal (hY0 ω)]
    rw [this, girs_wl r hY hcei (ξ := fun ω => ‖ξ ω‖ₑ) (measurable_enorm.comp hξm.measurable)]
    exact hξi.2
  refine ⟨hint, ?_⟩
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hξi]
    have h1 : ∫⁻ ω, ENNReal.ofReal (ξ ω * Y ω) ∂Q = ∫⁻ ω, ENNReal.ofReal (ξ ω) ∂Q := by
      refine Eq.trans ?_ (girs_wl r hY hcei (ξ := fun ω => ENNReal.ofReal (ξ ω))
        (ENNReal.measurable_ofReal.comp hξm.measurable))
      congr 1; funext ω; rw [ENNReal.ofReal_mul' (hY0 ω)]
    have h2 : ∫⁻ ω, ENNReal.ofReal (-(ξ ω * Y ω)) ∂Q = ∫⁻ ω, ENNReal.ofReal (-ξ ω) ∂Q := by
      refine Eq.trans ?_ (girs_wl r hY hcei (ξ := fun ω => ENNReal.ofReal (-ξ ω))
        (ENNReal.measurable_ofReal.comp (measurable_neg.comp hξm.measurable)))
      congr 1; funext ω; rw [← ENNReal.ofReal_mul' (hY0 ω), neg_mul]
    rw [h1, h2]
noncomputable def girsY (D : MD T 𝓕 Q) (φ I : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (s t : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  Real.exp ((I t ω - I s ω) - D.qv φ s t ω / 2)
noncomputable def girsX (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (s t : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  (D.M t ω - D.M s ω) - ∫ u in (s : ℝ)..(t : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω
noncomputable def girsA (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  ∫ u in (s : ℝ)..(t : ℝ), D.a (D.pr u) ω
noncomputable def girsE (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (s t : Set.Icc (0 : ℝ) T) (μ : ℝ) (ω : Ω) : ℝ :=
  Real.exp (μ * D.girsX φ s t ω - μ ^ 2 / 2 * D.girsA s t ω)
lemma girs_prog_sq (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) :
    IsStronglyProgressive 𝓕 (fun s ω => φ s ω ^ 2 * D.a s ω) := by
  have := (hφ.mul hφ).mul D.a_prog
  simpa [sq] using this
lemma girs_prog_pa (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) :
    IsStronglyProgressive 𝓕 (fun s ω => φ s ω * D.a s ω) := hφ.mul D.a_prog
lemma girs_M_sm (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) : StronglyMeasurable[𝓕 t] (D.M t) :=
  D.mart.1 t
lemma girs_qv_sm (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) :
    StronglyMeasurable[𝓕 t] (fun ω => D.qv φ s t ω) :=
  D.girs_tint (D.girs_prog_sq hφ) t s hst
lemma girs_X_sm (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) :
    StronglyMeasurable[𝓕 t] (D.girsX φ s t) :=
  ((D.girs_M_sm t).sub ((D.girs_M_sm s).mono (𝓕.mono hst))).sub
    (D.girs_tint (D.girs_prog_pa hφ) t s hst)
lemma girs_A_sm (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) :
    StronglyMeasurable[𝓕 t] (D.girsA s t) :=
  D.girs_tint D.a_prog t s hst
lemma girs_Y_sm (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (hI : D.IsSI φ I) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) :
    StronglyMeasurable[𝓕 t] (D.girsY φ I s t) := by
  have h : StronglyMeasurable[𝓕 t] (fun ω => (I t ω - I s ω) - D.qv φ s t ω / 2) :=
    ((hI.1 t).sub ((hI.1 s).mono (𝓕.mono hst))).sub ((continuous_id.div_const (2 : ℝ)).comp_stronglyMeasurable (D.girs_qv_sm hφ s t hst))
  exact (Real.continuous_exp.comp_stronglyMeasurable h)
lemma girs_E_sm (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (μ : ℝ) :
    StronglyMeasurable[𝓕 t] (D.girsE φ s t μ) := by
  have h : StronglyMeasurable[𝓕 t]
      (fun ω => μ * D.girsX φ s t ω - μ ^ 2 / 2 * D.girsA s t ω) :=
    ((D.girs_X_sm hφ s t hst).const_mul μ).sub ((D.girs_A_sm s t hst).const_mul _)
  exact (Real.continuous_exp.comp_stronglyMeasurable h)
lemma girs_A_bd (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (ω : Ω) :
    0 ≤ D.girsA s t ω ∧ D.girsA s t ω ≤ D.S * ((t : ℝ) - s) := by
  have hst' : (s : ℝ) ≤ t := hst
  unfold girsA
  constructor
  · exact intervalIntegral.integral_nonneg hst' fun u _ => D.a_nonneg _ _
  · have := intervalIntegral.integral_mono_on hst'
      (D.girs_ii D.a_prog D.S (fun s ω => by rw [abs_of_nonneg (D.a_nonneg s ω)]; exact D.a_le s ω)
        ω _ _) intervalIntegrable_const (fun u _ => D.a_le (D.pr u) ω)
    simpa [mul_comm] using this
lemma girs_qv_add (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (μ : ℝ) (s t : ℝ)
    (ω : Ω) :
    D.qv (fun s ω => φ s ω + μ * 1) s t ω = D.qv φ s t ω
      + 2 * μ * (∫ u in s..t, φ (D.pr u) ω * D.a (D.pr u) ω)
      + μ ^ 2 * (∫ u in s..t, D.a (D.pr u) ω) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB D.t0 ω)
  have i1 : IntervalIntegrable (fun u => φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω) volume s t :=
    D.girs_ii (D.girs_prog_sq hφ) (B ^ 2 * D.S) (fun s ω => by
      rw [abs_mul, abs_pow, abs_of_nonneg (D.a_nonneg s ω)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB s ω) 2) (D.a_le s ω)
        (D.a_nonneg s ω) (by positivity)) ω s t
  have i2 : IntervalIntegrable (fun u => φ (D.pr u) ω * D.a (D.pr u) ω) volume s t :=
    D.girs_ii (D.girs_prog_pa hφ) (B * D.S) (fun s ω => by
      rw [abs_mul, abs_of_nonneg (D.a_nonneg s ω)]
      exact mul_le_mul (hB s ω) (D.a_le s ω) (D.a_nonneg s ω) hB0) ω s t
  have i3 : IntervalIntegrable (fun u => D.a (D.pr u) ω) volume s t :=
    D.girs_ii D.a_prog D.S (fun s ω => by rw [abs_of_nonneg (D.a_nonneg s ω)]; exact D.a_le s ω)
      ω s t
  simp only [qv]
  calc ∫ u in s..t, (φ (D.pr u) ω + μ * 1) ^ 2 * D.a (D.pr u) ω
      = ∫ u in s..t, ((φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω
          + 2 * μ * (φ (D.pr u) ω * D.a (D.pr u) ω)) + μ ^ 2 * D.a (D.pr u) ω) := by
        congr 1; funext u; ring
    _ = _ := by
        rw [intervalIntegral.integral_add (i1.add (i2.const_mul _)) (i3.const_mul _),
          intervalIntegral.integral_add i1 (i2.const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
lemma girs_cei [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (μ : ℝ) (G : Set Ω) (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, ENNReal.ofReal (D.girsY φ I s t ω * D.girsE φ s t μ ω) ∂Q = Q G := by
  have hI' : D.IsSI (fun s ω => φ s ω + μ * 1)
      (fun t ω => I t ω + μ * (D.M t ω - D.M D.t0 ω)) := D.SI_add hI (D.SI_smul μ D.SI_one) measurable_const
  have hφ' : IsStronglyProgressive 𝓕 (fun s ω => φ s ω + μ * 1) :=
    hφ.add (isStronglyProgressive_const 𝓕 (μ * 1))
  have hB' : ∀ s ω, |φ s ω + μ * 1| ≤ B + |μ| := fun s ω => by
    rw [mul_one]; exact (abs_add_le _ _).trans (add_le_add_left (hB s ω) _)
  have h := D.SI_cei hφ' (B + |μ|) hB' hI' s t hst 1 G hG
  rw [← h]
  refine lintegral_congr fun ω => ?_
  congr 1
  rw [D.girs_qv_add hφ B hB μ]
  unfold girsY girsE girsX girsA
  rw [← Real.exp_add]
  congr 1
  ring
lemma girs_deriv (F F' : ℝ → Ω → ℝ) (bnd : Ω → ℝ) (C : ℝ)
    (hFm : ∀ μ, AEStronglyMeasurable (F μ) Q) (hF'm : ∀ μ, AEStronglyMeasurable (F' μ) Q)
    (hFi : ∀ μ ∈ Metric.ball (0 : ℝ) 1, Integrable (F μ) Q) (hbi : Integrable bnd Q)
    (hb : ∀ ω, ∀ μ ∈ Metric.ball (0 : ℝ) 1, ‖F' μ ω‖ ≤ bnd ω)
    (hd : ∀ ω, ∀ μ ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun μ => F μ ω) (F' μ ω) μ)
    (hc : ∀ μ ∈ Metric.ball (0 : ℝ) 1, ∫ ω, F μ ω ∂Q = C) (x₀ : ℝ)
    (hx₀ : x₀ ∈ Metric.ball (0 : ℝ) 1) :
    Integrable (F' x₀) Q ∧ ∫ ω, F' x₀ ω ∂Q = 0 := by
  have hs : Metric.ball (0 : ℝ) 1 ∈ 𝓝 x₀ := Metric.isOpen_ball.mem_nhds hx₀
  obtain ⟨hi, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Q) (F := F)
    (F' := F') (bound := bnd) hs (Eventually.of_forall fun μ => hFm μ) (hFi x₀ hx₀) (hF'm x₀)
    (ae_of_all _ fun ω μ hμ => hb ω μ hμ) hbi (ae_of_all _ fun ω μ hμ => hd ω μ hμ)
  refine ⟨hi, ?_⟩
  have h2 : HasDerivAt (fun _ : ℝ => C) (∫ ω, F' x₀ ω ∂Q) x₀ := by
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [hs] with μ hμ
    exact (hc μ hμ).symm
  exact h2.unique (hasDerivAt_const x₀ C)
lemma girs_wiYE [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (μ : ℝ) {ξ : Ω → ℝ}
    (hξm : StronglyMeasurable[𝓕 s] ξ) (hξi : Integrable ξ Q) :
    Integrable (fun ω => ξ ω * (D.girsY φ I s t ω * D.girsE φ s t μ ω)) Q ∧
      ∫ ω, ξ ω * (D.girsY φ I s t ω * D.girsE φ s t μ ω) ∂Q = ∫ ω, ξ ω ∂Q :=
  girs_wi s ((((D.girs_Y_sm hφ hI s t hst).mono (𝓕.le t)).measurable).mul
      (((D.girs_E_sm hφ s t hst μ).mono (𝓕.le t)).measurable))
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun G hG => D.girs_cei hφ B hB hI s t hst μ G hG) hξm hξi
lemma girs_Kint [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) (c : ℝ) {ξ : Ω → ℝ}
    (hξm : StronglyMeasurable[𝓕 s] ξ) (hξi : Integrable ξ Q) :
    Integrable (fun ω => |ξ ω| * (D.girsY φ I s t ω * Real.exp (c * |D.girsX φ s t ω|))) Q := by
  have hξa : StronglyMeasurable[𝓕 s] (fun ω => |ξ ω|) :=
    continuous_abs.comp_stronglyMeasurable hξm
  have h1 := (D.girs_wiYE hφ B hB hI s t hst c hξa hξi.abs).1
  have h2 := (D.girs_wiYE hφ B hB hI s t hst (-c) hξa hξi.abs).1
  have hYm := ((D.girs_Y_sm hφ hI s t hst).mono (𝓕.le t)).measurable
  have hXm := ((D.girs_X_sm hφ s t hst).mono (𝓕.le t)).measurable
  have hξm' := (hξm.mono (𝓕.le s)).measurable
  set K := D.S * ((t : ℝ) - s)
  refine ((h1.add h2).const_mul (Real.exp (c ^ 2 / 2 * K))).mono' (by fun_prop)
    (ae_of_all _ fun ω => ?_)
  have hA := D.girs_A_bd s t hst ω
  set X := D.girsX φ s t ω
  set dA := D.girsA s t ω
  have hY := (Real.exp_pos ((I t ω - I s ω) - D.qv φ s t ω / 2)).le
  simp only [girsE, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  have k1 : Real.exp (c * |X|) ≤ Real.exp (c * X) + Real.exp (-c * X) := by
    rcases abs_cases X with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-c * X)]
    · rw [h]; have : c * -X = -c * X := by ring
      rw [this]; linarith [Real.exp_pos (c * X)]
  have k2 : ∀ μ : ℝ, μ ^ 2 = c ^ 2 → Real.exp (μ * X) ≤
      Real.exp (c ^ 2 / 2 * K) * Real.exp (μ * X - μ ^ 2 / 2 * dA) := fun μ hμ => by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hμ]
    nlinarith [hA.2, sq_nonneg c]
  have hξ0 := abs_nonneg (ξ ω)
  calc |ξ ω| * (Real.exp ((I t ω - I s ω) - D.qv φ s t ω / 2) * Real.exp (c * |X|))
      ≤ |ξ ω| * (Real.exp ((I t ω - I s ω) - D.qv φ s t ω / 2) *
          (Real.exp (c ^ 2 / 2 * K) * Real.exp (c * X - c ^ 2 / 2 * dA)
            + Real.exp (c ^ 2 / 2 * K) * Real.exp (-c * X - (-c) ^ 2 / 2 * dA))) := by
        gcongr
        exact k1.trans (add_le_add (k2 c rfl) (k2 (-c) (by ring)))
    _ = _ := by simp only [girsY, Pi.add_apply]; ring
lemma girs_pt (ξ Y E X dA K μ : ℝ) (hY : 0 ≤ Y) (hE0 : 0 ≤ E) (hE : E ≤ Real.exp |X|)
    (hA0 : 0 ≤ dA) (hAK : dA ≤ K) (hμ : |μ| ≤ 1) :
    |ξ * (Y * (E * (X - μ * dA)))| ≤ (4 + 2 * K ^ 2 + 2 * K) * (|ξ| * (Y * Real.exp (2 * |X|)))
    ∧ |ξ * (Y * (E * ((X - μ * dA) ^ 2 - dA)))|
        ≤ (4 + 2 * K ^ 2 + 2 * K) * (|ξ| * (Y * Real.exp (2 * |X|))) := by
  set x := |X| with hx
  have hx0 : 0 ≤ x := abs_nonneg X
  set e1 := Real.exp x
  have he2 : Real.exp (2 * x) = e1 * e1 := by rw [← Real.exp_add]; ring_nf
  have hxe : x + 1 ≤ e1 := Real.add_one_le_exp x
  have hq : 1 + x + x ^ 2 / 2 ≤ e1 := Real.quadratic_le_exp_of_nonneg hx0
  have hK0 : 0 ≤ K := hA0.trans hAK
  have hμd : |μ * dA| ≤ K := by
    rw [abs_mul, abs_of_nonneg hA0]
    nlinarith [abs_nonneg μ]
  have hd1 : |X - μ * dA| ≤ x + K := (abs_sub _ _).trans (add_le_add le_rfl hμd)
  have hd2 : |(X - μ * dA) ^ 2 - dA| ≤ (x + K) ^ 2 + K := by
    refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_of_nonneg hA0]; exact hAK))
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
  have hξ0 := abs_nonneg ξ
  have hYξ : 0 ≤ |ξ| * Y := mul_nonneg hξ0 hY
  have he0 : 0 ≤ e1 := (Real.exp_pos _).le
  have he1 : 1 ≤ e1 := by linarith
  have hb1 : e1 * (x + K) ≤ (4 + 2 * K ^ 2 + 2 * K) * (e1 * e1) := by
    have a1 : e1 * x ≤ e1 * e1 := mul_le_mul_of_nonneg_left (by linarith) he0
    have a2 : K * e1 * 1 ≤ K * e1 * e1 := mul_le_mul_of_nonneg_left he1 (mul_nonneg hK0 he0)
    have a3 : 0 ≤ (3 + 2 * K ^ 2 + K) * (e1 * e1) := by positivity
    nlinarith
  have hb2 : e1 * ((x + K) ^ 2 + K) ≤ (4 + 2 * K ^ 2 + 2 * K) * (e1 * e1) := by
    have h : (x + K) ^ 2 + K ≤ (4 + 2 * K ^ 2 + 2 * K) * e1 := by
      nlinarith [sq_nonneg (x - K)]
    have := mul_le_mul_of_nonneg_left h he0
    linarith
  constructor
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hY, abs_of_nonneg hE0, he2]
    have : E * |X - μ * dA| ≤ (4 + 2 * K ^ 2 + 2 * K) * (e1 * e1) := by
      calc E * |X - μ * dA| ≤ e1 * (x + K) :=
            mul_le_mul hE hd1 (abs_nonneg _) (Real.exp_pos _).le
        _ ≤ _ := hb1
    calc |ξ| * (Y * (E * |X - μ * dA|)) = (|ξ| * Y) * (E * |X - μ * dA|) := by ring
      _ ≤ (|ξ| * Y) * ((4 + 2 * K ^ 2 + 2 * K) * (e1 * e1)) := mul_le_mul_of_nonneg_left this hYξ
      _ = _ := by ring
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hY, abs_of_nonneg hE0, he2]
    have : E * |(X - μ * dA) ^ 2 - dA| ≤ (4 + 2 * K ^ 2 + 2 * K) * (e1 * e1) := by
      calc E * |(X - μ * dA) ^ 2 - dA| ≤ e1 * ((x + K) ^ 2 + K) :=
            mul_le_mul hE hd2 (abs_nonneg _) (Real.exp_pos _).le
        _ ≤ _ := hb2
    calc |ξ| * (Y * (E * |(X - μ * dA) ^ 2 - dA|))
        = (|ξ| * Y) * (E * |(X - μ * dA) ^ 2 - dA|) := by ring
      _ ≤ (|ξ| * Y) * ((4 + 2 * K ^ 2 + 2 * K) * (e1 * e1)) := mul_le_mul_of_nonneg_left this hYξ
      _ = _ := by ring
lemma girs_hasDerivE (X dA μ : ℝ) :
    HasDerivAt (fun μ => Real.exp (μ * X - μ ^ 2 / 2 * dA))
      (Real.exp (μ * X - μ ^ 2 / 2 * dA) * (X - μ * dA)) μ := by
  have hg : HasDerivAt (fun μ : ℝ => μ * X - μ ^ 2 / 2 * dA) (X - μ * dA) μ := by
    refine (((hasDerivAt_id' μ).mul_const X).sub
      (((hasDerivAt_pow 2 μ).div_const 2).mul_const dA)).congr_deriv ?_
    norm_num
  exact hg.exp
lemma girs_key [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) {ξ : Ω → ℝ}
    (hξm : StronglyMeasurable[𝓕 s] ξ) (hξi : Integrable ξ Q) :
    (Integrable (fun ω => ξ ω * (D.girsY φ I s t ω * D.girsX φ s t ω)) Q ∧
      ∫ ω, ξ ω * (D.girsY φ I s t ω * D.girsX φ s t ω) ∂Q = 0) ∧
    (Integrable (fun ω => ξ ω * (D.girsY φ I s t ω * (D.girsX φ s t ω ^ 2 - D.girsA s t ω))) Q ∧
      ∫ ω, ξ ω * (D.girsY φ I s t ω * (D.girsX φ s t ω ^ 2 - D.girsA s t ω)) ∂Q = 0) := by
  have hYm := ((D.girs_Y_sm hφ hI s t hst).mono (𝓕.le t)).measurable
  have hXm := ((D.girs_X_sm hφ s t hst).mono (𝓕.le t)).measurable
  have hAm := ((D.girs_A_sm s t hst).mono (𝓕.le t)).measurable
  have hξm' := (hξm.mono (𝓕.le s)).measurable
  set Y := D.girsY φ I s t
  set X := D.girsX φ s t
  set dA := D.girsA s t
  set K := D.S * ((t : ℝ) - s)
  set Cb := 4 + 2 * K ^ 2 + 2 * K
  let F : ℝ → Ω → ℝ := fun μ ω => ξ ω * (Y ω * D.girsE φ s t μ ω)
  let F1 : ℝ → Ω → ℝ := fun μ ω => ξ ω * (Y ω * (D.girsE φ s t μ ω * (X ω - μ * dA ω)))
  let F2 : ℝ → Ω → ℝ := fun μ ω =>
    ξ ω * (Y ω * (D.girsE φ s t μ ω * ((X ω - μ * dA ω) ^ 2 - dA ω)))
  let bnd : Ω → ℝ := fun ω => Cb * (|ξ ω| * (Y ω * Real.exp (2 * |X ω|)))
  have hbi : Integrable bnd Q := (D.girs_Kint hφ B hB hI s t hst 2 hξm hξi).const_mul Cb
  have hEm : ∀ μ, Measurable (D.girsE φ s t μ) := fun μ =>
    ((D.girs_E_sm hφ s t hst μ).mono (𝓕.le t)).measurable
  have hEle : ∀ ω, ∀ μ ∈ Metric.ball (0 : ℝ) 1,
      0 ≤ D.girsE φ s t μ ω ∧ D.girsE φ s t μ ω ≤ Real.exp |X ω| := by
    intro ω μ hμ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hμ
    have hA := D.girs_A_bd s t hst ω
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
    have h1 : μ * X ω ≤ |X ω| := by
      calc μ * X ω ≤ |μ * X ω| := le_abs_self _
        _ = |μ| * |X ω| := abs_mul _ _
        _ ≤ 1 * |X ω| := mul_le_mul_of_nonneg_right hμ.le (abs_nonneg _)
        _ = |X ω| := one_mul _
    nlinarith [sq_nonneg μ, hA.1]
  have hpt : ∀ ω, ∀ μ ∈ Metric.ball (0 : ℝ) 1, ‖F1 μ ω‖ ≤ bnd ω ∧ ‖F2 μ ω‖ ≤ bnd ω := by
    intro ω μ hμ
    have hμ' : |μ| ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hμ; exact hμ.le
    have hA := D.girs_A_bd s t hst ω
    exact girs_pt (ξ ω) (Y ω) _ (X ω) (dA ω) K μ (Real.exp_pos _).le (hEle ω μ hμ).1
      (hEle ω μ hμ).2 hA.1 hA.2 hμ'
  have hd1 : ∀ ω, ∀ μ ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun μ => F μ ω) (F1 μ ω) μ := by
    intro ω μ _
    exact ((girs_hasDerivE (X ω) (dA ω) μ).const_mul (Y ω)).const_mul (ξ ω)
  have hd2 : ∀ ω, ∀ μ ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun μ => F1 μ ω) (F2 μ ω) μ := by
    intro ω μ _
    have h2 : HasDerivAt (fun μ : ℝ => X ω - μ * dA ω) (-dA ω) μ := by
      simpa using ((hasDerivAt_id μ).mul_const (dA ω)).const_sub (X ω)
    have := (((girs_hasDerivE (X ω) (dA ω) μ).mul h2).const_mul (Y ω)).const_mul (ξ ω)
    refine this.congr_deriv ?_
    show _ = ξ ω * (Y ω * (D.girsE φ s t μ ω * ((X ω - μ * dA ω) ^ 2 - dA ω)))
    simp only [girsE]
    ring
  have L1 := girs_deriv F F1 bnd (∫ ω, ξ ω ∂Q)
    (fun μ => (hξm'.mul (hYm.mul (hEm μ))).aestronglyMeasurable)
    (fun μ => (hξm'.mul (hYm.mul ((hEm μ).mul (hXm.sub (hAm.const_mul μ))))).aestronglyMeasurable)
    (fun μ _ => (D.girs_wiYE hφ B hB hI s t hst μ hξm hξi).1) hbi
    (fun ω μ hμ => (hpt ω μ hμ).1) hd1
    (fun μ _ => (D.girs_wiYE hφ B hB hI s t hst μ hξm hξi).2)
  have L2 := girs_deriv F1 F2 bnd 0
    (fun μ => (hξm'.mul (hYm.mul ((hEm μ).mul (hXm.sub (hAm.const_mul μ))))).aestronglyMeasurable)
    (fun μ => (hξm'.mul (hYm.mul ((hEm μ).mul
      (((hXm.sub (hAm.const_mul μ)).pow_const 2).sub hAm)))).aestronglyMeasurable)
    (fun μ hμ => (L1 μ hμ).1) hbi (fun ω μ hμ => (hpt ω μ hμ).2) hd2
    (fun μ hμ => (L1 μ hμ).2) 0 (Metric.mem_ball_self one_pos)
  have h0 := L1 0 (Metric.mem_ball_self one_pos)
  have e1 : F1 0 = fun ω => ξ ω * (Y ω * X ω) := by
    funext ω
    show ξ ω * (Y ω * (D.girsE φ s t 0 ω * (X ω - 0 * dA ω))) = _
    simp [girsE]
  have e2 : F2 0 = fun ω => ξ ω * (Y ω * (X ω ^ 2 - dA ω)) := by
    funext ω
    show ξ ω * (Y ω * (D.girsE φ s t 0 ω * ((X ω - 0 * dA ω) ^ 2 - dA ω))) = _
    simp [girsE]
  rw [e1] at h0
  rw [e2] at L2
  exact ⟨h0, L2⟩
lemma girs_wiY [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) {ξ : Ω → ℝ}
    (hξm : StronglyMeasurable[𝓕 s] ξ) (hξi : Integrable ξ Q) :
    Integrable (fun ω => ξ ω * D.girsY φ I s t ω) Q ∧
      ∫ ω, ξ ω * D.girsY φ I s t ω ∂Q = ∫ ω, ξ ω ∂Q := by
  have h := D.girs_wiYE hφ B hB hI s t hst 0 hξm hξi
  have e : ∀ ω, D.girsE φ s t 0 ω = 1 := fun ω => by simp [girsE]
  simp only [e, mul_one] at h
  exact h
lemma girs_Ychain (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B)
    (s t u : Set.Icc (0 : ℝ) T) (ω : Ω) :
    D.girsY φ I s t ω * D.girsY φ I t u ω = D.girsY φ I s u ω := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB D.t0 ω)
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun u => φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω)
      volume a b := fun a b =>
    D.girs_ii (D.girs_prog_sq hφ) (B ^ 2 * D.S) (fun s ω => by
      rw [abs_mul, abs_pow, abs_of_nonneg (D.a_nonneg s ω)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB s ω) 2) (D.a_le s ω)
        (D.a_nonneg s ω) (by positivity)) ω a b
  have hq : D.qv φ s t ω + D.qv φ t u ω = D.qv φ s u ω :=
    intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)
  unfold girsY
  rw [← Real.exp_add, ← hq]
  congr 1
  ring
lemma girs_tint_sub (D : MD T 𝓕 Q) {f : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hf : IsStronglyProgressive 𝓕 f) (C : ℝ) (hC : ∀ s ω, |f s ω| ≤ C) (a b c : ℝ) (ω : Ω) :
    (∫ u in a..b, f (D.pr u) ω) - ∫ u in a..c, f (D.pr u) ω = ∫ u in c..b, f (D.pr u) ω :=
  intervalIntegral.integral_interval_sub_left (D.girs_ii hf C hC ω _ _) (D.girs_ii hf C hC ω _ _)
theorem girsanov [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I) :
    IsProbabilityMeasure
        (Q.withDensity fun ω => ENNReal.ofReal (Real.exp (I D.tT ω - D.qv φ 0 T ω / 2))) ∧
      Martingale (fun t ω => D.M t ω - ∫ s in (0 : ℝ)..(t : ℝ), φ (D.pr s) ω * D.a (D.pr s) ω) 𝓕
        (Q.withDensity fun ω => ENNReal.ofReal (Real.exp (I D.tT ω - D.qv φ 0 T ω / 2))) ∧
      Martingale (fun t ω => (D.M t ω - ∫ s in (0 : ℝ)..(t : ℝ), φ (D.pr s) ω * D.a (D.pr s) ω) ^ 2
          - D.A t ω) 𝓕
        (Q.withDensity fun ω => ENNReal.ofReal (Real.exp (I D.tT ω - D.qv φ 0 T ω / 2))) := by
  set Z : Ω → ℝ := fun ω => Real.exp (I D.tT ω - D.qv φ 0 T ω / 2) with hZdef
  set Q' := Q.withDensity fun ω => ENNReal.ofReal (Z ω) with hQ'
  have hle0 : ∀ t : Set.Icc (0 : ℝ) T, D.t0 ≤ t := fun t => t.2.1
  have hleT : ∀ t : Set.Icc (0 : ℝ) T, t ≤ D.tT := fun t => t.2.2
  have hZY : Z =ᵐ[Q] D.girsY φ I D.t0 D.tT := by
    filter_upwards [D.SI_zero hI] with ω hω
    simp only [Z, girsY, hω, Pi.zero_apply, sub_zero]
    rfl
  have hqm : Measurable (fun ω => D.qv φ 0 T ω) :=
    ((D.girs_qv_sm hφ D.t0 D.tT (hleT _)).mono (𝓕.le _)).measurable
  have hZm : Measurable Z :=
    Real.measurable_exp.comp ((((hI.1 D.tT).mono (𝓕.le _)).measurable).sub (hqm.div_const 2))
  have hdens : Measurable (fun ω => ENNReal.ofReal (Z ω)) := hZm.ennreal_ofReal
  have htoReal : ∀ ω, (ENNReal.ofReal (Z ω)).toReal = Z ω := fun ω =>
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hint' : ∀ g : Ω → ℝ, Integrable g Q' ↔ Integrable (fun ω => Z ω * g ω) Q := by
    intro g
    rw [hQ', integrable_withDensity_iff_integrable_smul' hdens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [htoReal, smul_eq_mul]
  have hsetint : ∀ (g : Ω → ℝ) (G : Set Ω), MeasurableSet G →
      ∫ ω in G, g ω ∂Q' = ∫ ω, Z ω * G.indicator g ω ∂Q := by
    intro g G hG
    rw [hQ', setIntegral_withDensity_eq_setIntegral_toReal_smul hdens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g hG]
    simp only [htoReal, smul_eq_mul]
    rw [← integral_indicator hG]
    congr 1
    funext ω
    by_cases h : ω ∈ G <;> simp [h]
  have hceiY : ∀ s t : Set.Icc (0 : ℝ) T, s ≤ t → ∀ G, MeasurableSet[𝓕 s] G →
      ∫⁻ ω in G, ENNReal.ofReal (D.girsY φ I s t ω) ∂Q = Q G := by
    intro s t hst G hG
    have h := D.girs_cei hφ B hB hI s t hst 0 G hG
    have e : ∀ ω, D.girsE φ s t 0 ω = 1 := fun ω => by simp [girsE]
    simp only [e, mul_one] at h
    exact h
  have hprob : IsProbabilityMeasure Q' := by
    constructor
    rw [hQ', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [lintegral_congr_ae (hZY.mono fun ω h => by rw [h])]
    have := hceiY D.t0 D.tT (hleT _) Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [this, measure_univ]
  have hlift : ∀ (t : Set.Icc (0 : ℝ) T) (f : Ω → ℝ), StronglyMeasurable[𝓕 t] f →
      Integrable (fun ω => D.girsY φ I D.t0 t ω * f ω) Q →
      Integrable (fun ω => Z ω * f ω) Q ∧
        ∫ ω, Z ω * f ω ∂Q = ∫ ω, D.girsY φ I D.t0 t ω * f ω ∂Q := by
    intro t f hf hi
    have hξm : StronglyMeasurable[𝓕 t] (fun ω => D.girsY φ I D.t0 t ω * f ω) :=
      (D.girs_Y_sm hφ hI D.t0 t (hle0 t)).mul hf
    obtain ⟨h1, h2⟩ := D.girs_wiY hφ B hB hI t D.tT (hleT t) hξm hi
    have heq : (fun ω => Z ω * f ω) =ᵐ[Q] (fun ω => (D.girsY φ I D.t0 t ω * f ω) * D.girsY φ I t D.tT ω) := by
      filter_upwards [hZY] with ω hω
      rw [hω, ← D.girs_Ychain hφ B hB D.t0 t D.tT ω]
      ring
    exact ⟨h1.congr heq.symm, (integral_congr_ae heq).trans h2⟩
  have hmart : ∀ P : Set.Icc (0 : ℝ) T → Ω → ℝ, (∀ t, StronglyMeasurable[𝓕 t] (P t)) →
      (∀ t, Integrable (fun ω => D.girsY φ I D.t0 t ω * P t ω) Q) →
      (∀ s t : Set.Icc (0 : ℝ) T, s ≤ t → ∀ G, MeasurableSet[𝓕 s] G →
        ∫ ω, D.girsY φ I D.t0 t ω * G.indicator (P t) ω ∂Q = ∫ ω, D.girsY φ I D.t0 s ω * G.indicator (P s) ω ∂Q) →
      Martingale P 𝓕 Q' := by
    intro P hPm hPi hPeq
    have := hprob
    refine ⟨hPm, fun s t hst => ?_⟩
    have hindi : ∀ (r : Set.Icc (0 : ℝ) T) (G : Set Ω), MeasurableSet[𝓕 r] G →
        Integrable (fun ω => D.girsY φ I D.t0 r ω * G.indicator (P r) ω) Q := by
      intro r G hG
      refine ((hPi r).indicator (𝓕.le r G hG)).congr (ae_of_all _ fun ω => ?_)
      by_cases h : ω ∈ G <;> simp [h]
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) ?_ ?_ ?_
      (hPm s).aestronglyMeasurable).symm
    · exact (hint' _).2 (hlift t (P t) (hPm t) (hPi t)).1
    · intro G _ _
      exact ((hint' _).2 (hlift s (P s) (hPm s) (hPi s)).1).integrableOn
    · intro G hG _
      rw [hsetint _ G (𝓕.le s G hG), hsetint _ G (𝓕.le s G hG),
        (hlift s _ ((hPm s).indicator hG) (hindi s G hG)).2,
        (hlift t _ ((hPm t).indicator (𝓕.mono hst G hG)) (hindi t G (𝓕.mono hst G hG))).2]
      exact (hPeq s t hst G hG).symm
  have hpa : ∀ s ω, |φ s ω * D.a s ω| ≤ |B| * D.S := fun s ω => by
    rw [abs_mul, abs_of_nonneg (D.a_nonneg s ω)]
    exact mul_le_mul ((hB s ω).trans (le_abs_self B)) (D.a_le s ω) (D.a_nonneg s ω) (abs_nonneg B)
  have haa : ∀ s ω, |D.a s ω| ≤ D.S := fun s ω => by
    rw [abs_of_nonneg (D.a_nonneg s ω)]; exact D.a_le s ω
  have hNsub : ∀ (s t : Set.Icc (0 : ℝ) T) (ω : Ω),
      (D.M t ω - ∫ u in (0 : ℝ)..(t : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω)
        = (D.M s ω - ∫ u in (0 : ℝ)..(s : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω)
          + D.girsX φ s t ω := by
    intro s t ω
    have := D.girs_tint_sub (D.girs_prog_pa hφ) _ hpa 0 t s ω
    beta_reduce at this
    unfold girsX
    linarith
  have hN0 : ∀ (t : Set.Icc (0 : ℝ) T) (ω : Ω),
      (D.M t ω - ∫ u in (0 : ℝ)..(t : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω)
        = D.M D.t0 ω + D.girsX φ D.t0 t ω := by
    intro t ω
    rw [hNsub D.t0 t ω]
    simp [MD.t0]
  have hAsub : ∀ (s t : Set.Icc (0 : ℝ) T) (ω : Ω), D.A t ω = D.A s ω + D.girsA s t ω := by
    intro s t ω
    have := D.girs_tint_sub D.a_prog _ haa 0 t s ω
    unfold MD.A girsA
    linarith
  have hNm : ∀ t : Set.Icc (0 : ℝ) T, StronglyMeasurable[𝓕 t]
      (fun ω => D.M t ω - ∫ u in (0 : ℝ)..(t : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω) :=
    fun t => (D.girs_M_sm t).sub (D.girs_tint (D.girs_prog_pa hφ) t 0 t.2.1)
  have hAm : ∀ t : Set.Icc (0 : ℝ) T, StronglyMeasurable[𝓕 t] (fun ω => D.A t ω) :=
    fun t => D.girs_tint D.a_prog t 0 t.2.1
  have hVm : ∀ t : Set.Icc (0 : ℝ) T, StronglyMeasurable[𝓕 t]
      (fun ω => (D.M t ω - ∫ u in (0 : ℝ)..(t : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω) ^ 2
        - D.A t ω) :=
    fun t => ((hNm t).pow 2).sub (hAm t)
  have hYm : ∀ s t : Set.Icc (0 : ℝ) T, s ≤ t → StronglyMeasurable[𝓕 t] (D.girsY φ I s t) :=
    fun s t hst => D.girs_Y_sm hφ hI s t hst
  have hYi : ∀ s t : Set.Icc (0 : ℝ) T, s ≤ t → Integrable (D.girsY φ I s t) Q := by
    intro s t hst
    have := (D.girs_wiY hφ B hB hI s t hst (ξ := fun _ => (1 : ℝ)) stronglyMeasurable_const
      (integrable_const _)).1
    simpa using this
  have hM0m := D.girs_M_sm D.t0
  have hM0i := D.mart.integrable D.t0
  have hM0sq : Integrable (fun ω => D.M D.t0 ω ^ 2) Q := by
    have := D.mart2.integrable D.t0
    simpa [MD.t0] using this
  have hM0sqm : StronglyMeasurable[𝓕 D.t0] (fun ω => D.M D.t0 ω ^ 2) := hM0m.pow 2
  have h1m : StronglyMeasurable[𝓕 D.t0] (fun _ : Ω => (1 : ℝ)) := stronglyMeasurable_const
  have h1i : Integrable (fun _ : Ω => (1 : ℝ)) Q := integrable_const _
  have JN : ∀ t : Set.Icc (0 : ℝ) T, Integrable (fun ω => D.girsY φ I D.t0 t ω *
      (D.M t ω - ∫ u in (0 : ℝ)..(t : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω)) Q := by
    intro t
    have a := (D.girs_wiY hφ B hB hI D.t0 t (hle0 t) hM0m hM0i).1
    have b := (D.girs_key hφ B hB hI D.t0 t (hle0 t) h1m h1i).1.1
    refine (a.add b).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply]
    rw [hN0 t ω]
    ring
  have JV : ∀ t : Set.Icc (0 : ℝ) T, Integrable (fun ω => D.girsY φ I D.t0 t ω *
      ((D.M t ω - ∫ u in (0 : ℝ)..(t : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω) ^ 2 - D.A t ω)) Q := by
    intro t
    have a := (D.girs_wiY hφ B hB hI D.t0 t (hle0 t) hM0sqm hM0sq).1
    have b := (D.girs_key hφ B hB hI D.t0 t (hle0 t) hM0m hM0i).1.1
    have c := (D.girs_key hφ B hB hI D.t0 t (hle0 t) h1m h1i).2.1
    refine (a.add ((b.const_mul 2).add c)).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply]
    have hA : D.A t ω = D.girsA D.t0 t ω := rfl
    rw [hN0 t ω, hA]
    ring
  refine ⟨hprob, hmart _ hNm JN ?_, hmart _ hVm JV ?_⟩
  · intro s t hst G hG
    have hξ1m : StronglyMeasurable[𝓕 s] (G.indicator fun ω => D.girsY φ I D.t0 s ω *
        (D.M s ω - ∫ u in (0 : ℝ)..(s : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω)) :=
      ((hYm D.t0 s (hle0 s)).mul (hNm s)).indicator hG
    have hξ1i := (JN s).indicator (𝓕.le s G hG)
    have hξ2m : StronglyMeasurable[𝓕 s] (G.indicator (D.girsY φ I D.t0 s)) :=
      (hYm D.t0 s (hle0 s)).indicator hG
    have hξ2i := (hYi D.t0 s (hle0 s)).indicator (𝓕.le s G hG)
    have w := D.girs_wiY hφ B hB hI s t hst hξ1m hξ1i
    have k := (D.girs_key hφ B hB hI s t hst hξ2m hξ2i).1
    calc _ = ∫ ω, ((G.indicator fun ω => D.girsY φ I D.t0 s ω *
          (D.M s ω - ∫ u in (0 : ℝ)..(s : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω)) ω
            * D.girsY φ I s t ω
          + G.indicator (D.girsY φ I D.t0 s) ω * (D.girsY φ I s t ω * D.girsX φ s t ω)) ∂Q := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          by_cases h : ω ∈ G
          · simp only [Set.indicator_of_mem h]
            rw [← D.girs_Ychain hφ B hB D.t0 s t ω, hNsub s t ω]
            ring
          · simp only [Set.indicator_of_notMem h]
            ring
      _ = _ := by
          rw [integral_add w.1 k.1, w.2, k.2, add_zero]
          congr 1
          funext ω
          by_cases h : ω ∈ G <;> simp [h]
  · intro s t hst G hG
    have hξ1m : StronglyMeasurable[𝓕 s] (G.indicator fun ω => D.girsY φ I D.t0 s ω *
        ((D.M s ω - ∫ u in (0 : ℝ)..(s : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω) ^ 2 - D.A s ω)) :=
      ((hYm D.t0 s (hle0 s)).mul (hVm s)).indicator hG
    have hξ1i := (JV s).indicator (𝓕.le s G hG)
    have hξ2m : StronglyMeasurable[𝓕 s] (G.indicator (D.girsY φ I D.t0 s)) :=
      (hYm D.t0 s (hle0 s)).indicator hG
    have hξ2i := (hYi D.t0 s (hle0 s)).indicator (𝓕.le s G hG)
    have hξ3m : StronglyMeasurable[𝓕 s] (G.indicator fun ω => D.girsY φ I D.t0 s ω *
        (D.M s ω - ∫ u in (0 : ℝ)..(s : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω)) :=
      ((hYm D.t0 s (hle0 s)).mul (hNm s)).indicator hG
    have hξ3i := (JN s).indicator (𝓕.le s G hG)
    have w := D.girs_wiY hφ B hB hI s t hst hξ1m hξ1i
    have k2 := (D.girs_key hφ B hB hI s t hst hξ2m hξ2i).2
    have k3 := (D.girs_key hφ B hB hI s t hst hξ3m hξ3i).1
    calc _ = ∫ ω, ((G.indicator fun ω => D.girsY φ I D.t0 s ω *
          ((D.M s ω - ∫ u in (0 : ℝ)..(s : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω) ^ 2 - D.A s ω)) ω
            * D.girsY φ I s t ω
          + (G.indicator (D.girsY φ I D.t0 s) ω *
              (D.girsY φ I s t ω * (D.girsX φ s t ω ^ 2 - D.girsA s t ω))
            + 2 * ((G.indicator fun ω => D.girsY φ I D.t0 s ω *
              (D.M s ω - ∫ u in (0 : ℝ)..(s : ℝ), φ (D.pr u) ω * D.a (D.pr u) ω)) ω
                * (D.girsY φ I s t ω * D.girsX φ s t ω)))) ∂Q := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          by_cases h : ω ∈ G
          · simp only [Set.indicator_of_mem h]
            rw [← D.girs_Ychain hφ B hB D.t0 s t ω, hNsub s t ω, hAsub s t ω]
            ring
          · simp only [Set.indicator_of_notMem h]
            ring
      _ = _ := by
          have e1 := integral_add w.1 (k2.1.add (k3.1.const_mul 2))
          have e2 := integral_add k2.1 (k3.1.const_mul 2)
          simp only [Pi.add_apply] at e1 e2
          rw [e1, e2, integral_const_mul, w.2, k2.2, k3.2, mul_zero, add_zero, add_zero]
          congr 1
          funext ω
          by_cases h : ω ∈ G <;> simp [h]
end MD
end DRS


