-- Prove2me | solution 1 for MinimaxAltRegret.Main.sampledRun_expectation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:54.902077+00:00
-- url     : https://prove2.me/submissions/54acf022-e339-4a08-9123-ca3fb90f345f

import Theorems.hex_4a.hex_41.Thm_MinimaxAltRegret_Main_proposition_C_1
open MeasureTheory
open scoped ENNReal

namespace DCore

theorem core {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) [IsFiniteMeasure ρ] (ν : Measure β) [IsFiniteMeasure ν]
    (L : Measure (α × β)) [IsFiniteMeasure L] (P : α × β → ℝ) (hP : Measurable P)
    (hP0 : ∀ z, 0 ≤ P z)
    (hrect : ∀ E B, MeasurableSet E → MeasurableSet B →
      L (E ×ˢ B) = ∫⁻ a in E, ∫⁻ y in B, ENNReal.ofReal (P (a, y)) ∂ν ∂ρ)
    (g : α × β → ℝ) (hg : Measurable g) (C : ℝ) (hgb : ∀ z, |g z| ≤ C) :
    Integrable (fun a => ∫ y, P (a, y) * g (a, y) ∂ν) ρ ∧
    ∫ z, g z ∂L = ∫ a, ∫ y, P (a, y) * g (a, y) ∂ν ∂ρ := by
  set W : α × β → ℝ≥0∞ := fun z => ENNReal.ofReal (P z) with hW
  have hWm : Measurable W := ENNReal.measurable_ofReal.comp hP
  have hL : L = (ρ.prod ν).withDensity W := by
    apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod
    · rintro _ ⟨E, hE, B, hB, rfl⟩
      rw [hrect E B hE hB, withDensity_apply _ (hE.prod hB), ← Measure.prod_restrict,
        lintegral_prod _ hWm.aemeasurable]
    · rw [← Set.univ_prod_univ, hrect _ _ MeasurableSet.univ MeasurableSet.univ,
        withDensity_apply _ (MeasurableSet.univ.prod MeasurableSet.univ), ← Measure.prod_restrict,
        lintegral_prod _ hWm.aemeasurable]
  have hfin : ∫⁻ z, W z ∂(ρ.prod ν) < ∞ := by
    have : (ρ.prod ν).withDensity W Set.univ < ∞ := by rw [← hL]; exact measure_lt_top _ _
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hPint : Integrable P (ρ.prod ν) := by
    refine ⟨hP.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hP0)]
    exact hfin
  have hPg : Integrable (fun z => P z * g z) (ρ.prod ν) := by
    exact hPint.mul_bdd hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hgb z)
  constructor
  · exact hPg.integral_prod_left
  · rw [hL, integral_withDensity_eq_integral_toReal_smul hWm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_prod _ hPg]
    congr 1; ext z
    simp [W, ENNReal.toReal_ofReal (hP0 z)]

end DCore

namespace DCore

theorem core2 {Ω β : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace β] (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν]
    (xv : Ω → β) (hxv : Measurable xv) (P : Ω × β → ℝ)
    (hP : @Measurable (Ω × β) ℝ (@Prod.instMeasurableSpace Ω β m _) _ P)
    (hP0 : ∀ z, 0 ≤ P z)
    (hrect : ∀ E B, MeasurableSet[m] E → MeasurableSet B →
      μ (E ∩ xv ⁻¹' B) = ∫⁻ a in E, ∫⁻ y in B, ENNReal.ofReal (P (a, y)) ∂ν ∂μ)
    (g : Ω × β → ℝ) (hg : @Measurable (Ω × β) ℝ (@Prod.instMeasurableSpace Ω β m _) _ g)
    (C : ℝ) (hgb : ∀ z, |g z| ≤ C) :
    Integrable (fun a => ∫ y, P (a, y) * g (a, y) ∂ν) μ ∧
    ∫ ω, g (ω, xv ω) ∂μ = ∫ a, ∫ y, P (a, y) * g (a, y) ∂ν ∂μ := by
  let mP : MeasurableSpace (Ω × β) := @Prod.instMeasurableSpace Ω β m _
  have hπ : @Measurable Ω (Ω × β) mΩ mP (fun ω => (ω, xv ω)) :=
    Measurable.prodMk (measurable_id'' hm) hxv
  let L : @Measure (Ω × β) mP := @Measure.map Ω (Ω × β) mΩ mP (fun ω => (ω, xv ω)) μ
  have : @IsFiniteMeasure (Ω × β) mP L := Measure.isFiniteMeasure_map (m := mΩ) μ _
  have hinner : ∀ B, MeasurableSet B →
      Measurable[m] (fun a => ∫⁻ y in B, ENNReal.ofReal (P (a, y)) ∂ν) := by
    intro B _
    exact @Measurable.lintegral_prod_right' Ω β m _ (ν.restrict B) _
      (fun z => ENNReal.ofReal (P z)) (ENNReal.measurable_ofReal.comp hP)
  have hrect' : ∀ E B, MeasurableSet[m] E → MeasurableSet B →
      L (E ×ˢ B) = ∫⁻ a in E, ∫⁻ y in B, ENNReal.ofReal (P (a, y)) ∂ν ∂(μ.trim hm) := by
    intro E B hE hB
    rw [@Measure.map_apply Ω (Ω × β) mΩ mP _ _ hπ _ (@MeasurableSet.prod Ω β m _ _ _ hE hB)]
    rw [restrict_trim hm μ hE, lintegral_trim hm (hinner B hB)]
    rw [← hrect E B hE hB]
    rfl
  obtain ⟨hint, heq⟩ := @core Ω β m _ (μ.trim hm) _ ν _ L _ P hP hP0 hrect' g hg C hgb
  have hPgm : @Measurable (Ω × β) ℝ mP _ (fun z => P z * g z) := hP.mul hg
  have hsm : StronglyMeasurable[m] (fun a => ∫ y, P (a, y) * g (a, y) ∂ν) :=
    @StronglyMeasurable.integral_prod_right' Ω β ℝ m _ ν _ _ _ _ hPgm.stronglyMeasurable
  refine ⟨integrable_of_integrable_trim hm hint, ?_⟩
  rw [integral_trim hm hsm, ← heq]
  have hgae := hg.aestronglyMeasurable (μ := L)
  exact (integral_map hπ.aemeasurable hgae).symm

end DCore
namespace MinimaxAltRegret.Main.DGood

variable {α : Type*} [MeasurableSpace α] {d : ℕ}

/-- `φ` agrees on `U` with a jointly measurable function. -/
def Good (U : Set (Point d)) (φ : α → Point d → ℝ) : Prop :=
  ∃ Φ : α × Point d → ℝ, Measurable Φ ∧ ∀ a, ∀ y ∈ U, φ a y = Φ (a, y)

variable {U : Set (Point d)}

theorem good_of_cont (hU : IsOpen U) {φ : α → Point d → ℝ}
    (hm : ∀ y, Measurable fun a => φ a y) (hc : ∀ a, ContinuousOn (φ a) U) : Good U φ := by
  classical
  let u : U → α → ℝ := fun y a => φ a y
  have hu : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a => (hc a).domRestrict) (fun y => hm y)
  refine ⟨fun z => if h : z.2 ∈ U then Function.uncurry u (⟨z.2, h⟩, z.1) else 0, ?_, ?_⟩
  · have hf : Measurable (fun z : {z : α × Point d // z.2 ∈ U} =>
        Function.uncurry u (⟨z.1.2, z.2⟩, z.1.1)) := by
      refine hu.comp (Measurable.prodMk ?_ ?_)
      · exact (measurable_snd.comp measurable_subtype_coe).subtype_mk
      · exact measurable_fst.comp measurable_subtype_coe
    have := Measurable.dite (s := {z : α × Point d | z.2 ∈ U}) hf
      (measurable_const (a := (0:ℝ))) (measurable_snd hU.measurableSet)
    convert this using 1
    funext z
    by_cases h : z.2 ∈ U
    · rw [dif_pos h, dif_pos (show z ∈ {z : α × Point d | z.2 ∈ U} from h)]
    · rw [dif_neg h, dif_neg (show z ∉ {z : α × Point d | z.2 ∈ U} from h)]
  · intro a y hy
    simp [hy, u]

theorem good_const' {c : α → ℝ} (hc : Measurable c) : Good U (fun a _ => c a) :=
  ⟨fun z => c z.1, hc.comp measurable_fst, fun _ _ _ => rfl⟩

theorem good_const (c : ℝ) : Good U (fun (_ : α) _ => c) := good_const' measurable_const

theorem Good.add {φ ψ : α → Point d → ℝ} (h1 : Good U φ) (h2 : Good U ψ) :
    Good U (fun a y => φ a y + ψ a y) := by
  obtain ⟨Φ, hΦ, e1⟩ := h1; obtain ⟨Ψ, hΨ, e2⟩ := h2
  exact ⟨fun z => Φ z + Ψ z, hΦ.add hΨ, fun a y hy => by simp [e1 a y hy, e2 a y hy]⟩

theorem Good.sub {φ ψ : α → Point d → ℝ} (h1 : Good U φ) (h2 : Good U ψ) :
    Good U (fun a y => φ a y - ψ a y) := by
  obtain ⟨Φ, hΦ, e1⟩ := h1; obtain ⟨Ψ, hΨ, e2⟩ := h2
  exact ⟨fun z => Φ z - Ψ z, hΦ.sub hΨ, fun a y hy => by simp [e1 a y hy, e2 a y hy]⟩

theorem Good.mul {φ ψ : α → Point d → ℝ} (h1 : Good U φ) (h2 : Good U ψ) :
    Good U (fun a y => φ a y * ψ a y) := by
  obtain ⟨Φ, hΦ, e1⟩ := h1; obtain ⟨Ψ, hΨ, e2⟩ := h2
  exact ⟨fun z => Φ z * Ψ z, hΦ.mul hΨ, fun a y hy => by simp [e1 a y hy, e2 a y hy]⟩

theorem Good.div {φ ψ : α → Point d → ℝ} (h1 : Good U φ) (h2 : Good U ψ) :
    Good U (fun a y => φ a y / ψ a y) := by
  obtain ⟨Φ, hΦ, e1⟩ := h1; obtain ⟨Ψ, hΨ, e2⟩ := h2
  exact ⟨fun z => Φ z / Ψ z, hΦ.div hΨ, fun a y hy => by simp [e1 a y hy, e2 a y hy]⟩

theorem Good.comp {φ : α → Point d → ℝ} (h1 : Good U φ) {F : ℝ → ℝ} (hF : Measurable F) :
    Good U (fun a y => F (φ a y)) := by
  obtain ⟨Φ, hΦ, e1⟩ := h1
  exact ⟨fun z => F (Φ z), hF.comp hΦ, fun a y hy => by simp [e1 a y hy]⟩

theorem Good.neg {φ : α → Point d → ℝ} (h1 : Good U φ) : Good U (fun a y => - φ a y) :=
  h1.comp measurable_neg

theorem good_sum {ι : Type*} (s : Finset ι) {φ : ι → α → Point d → ℝ}
    (h : ∀ i ∈ s, Good U (φ i)) : Good U (fun a y => ∑ i ∈ s, φ i a y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (good_const (α := α) (U := U) 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Good.integral {φ : α → Point d → ℝ} (h1 : Good U φ) (hU : MeasurableSet U)
    (μ : Measure (Point d)) [SFinite μ] :
    Measurable (fun a => ∫ y, φ a y ∂(μ.restrict U)) := by
  obtain ⟨Φ, hΦ, e1⟩ := h1
  have : (fun a => ∫ y, φ a y ∂(μ.restrict U)) = fun a => ∫ y, Φ (a, y) ∂(μ.restrict U) := by
    funext a
    exact setIntegral_congr_fun hU (fun y hy => e1 a y hy)
  rw [this]
  exact (hΦ.stronglyMeasurable.integral_prod_right' (ν := μ.restrict U)).measurable


theorem body_eq_interior {X : Set (Point d)} (hX : Convex ℝ X) :
    bodyMeasure X = volume.restrict (interior X) := by
  unfold bodyMeasure
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  constructor
  · exact measure_mono_null
      (show X \ interior X ⊆ frontier X from fun x hx => ⟨subset_closure hx.1, hx.2⟩)
      (hX.addHaar_frontier volume)
  · rw [Set.sdiff_eq_empty.mpr interior_subset]; exact measure_empty

section dens
variable {X : Set (Point d)} (hX : Convex ℝ X)
include hX

theorem good_EW {R : α → Point d → ℝ} (hR : Good (interior X) R) (η : ℝ) :
    Good (interior X) (fun a => continuousEW X η (R a)) := by
  unfold continuousEW
  rw [body_eq_interior hX]
  have h1 : Good (interior X) (fun a y => Real.exp (η * R a y)) :=
    hR.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  exact h1.div (good_const' (h1.integral isOpen_interior.measurableSet volume))

theorem measurable_mean {q F : α → Point d → ℝ} (hq : Good (interior X) q)
    (hF : Good (interior X) F) : Measurable (fun a => continuousMean X (q a) (F a)) := by
  unfold continuousMean
  rw [body_eq_interior hX]
  exact (hq.mul hF).integral isOpen_interior.measurableSet volume

theorem measurable_variance {q F : α → Point d → ℝ} (hq : Good (interior X) q)
    (hF : Good (interior X) F) : Measurable (fun a => continuousVariance X (q a) (F a)) := by
  unfold continuousVariance
  refine measurable_mean hX hq ?_
  exact ((hF.sub (good_const' (measurable_mean hX hq hF))).comp (measurable_id.pow_const 2))

theorem good_correction {R F : α → Point d → ℝ} (hR : Good (interior X) R)
    (hF : Good (interior X) F) (η : ℝ) :
    Good (interior X) (fun a => continuousCorrection X η (R a) (F a)) := by
  unfold continuousCorrection continuousGamma
  have hq := good_EW hX hR η
  have hm := good_const' (U := interior X) (measurable_mean hX hq hF)
  have hv := good_const' (U := interior X) (measurable_variance hX hq hF)
  refine hq.mul ?_
  exact (((good_const 1).sub ((good_const (4*η)).mul (hF.sub hm))).sub
    ((good_const (2*η^2)).mul ((((hF.sub hm).comp (measurable_id.pow_const 2))).sub hv)))

theorem good_density {T t : ℕ} {f : ℕ → α → Point d → ℝ}
    (hf : ∀ s < t, Good (interior X) (f s)) :
    Good (interior X) (fun a => continuousDensity X T (fun s => f s a) t) := by
  have hpad : ∀ s < t, Good (interior X) (fun a => continuousPadded T (fun s => f s a) s) := by
    intro s hs
    by_cases h : s < T
    · simpa [continuousPadded, h] using hf s hs
    · simp only [continuousPadded, h, if_false]
      exact (good_const (α := α) (U := interior X) 0)
  have hprev : ∀ s ≤ t, Good (interior X) (fun a => continuousPrevious T (fun s => f s a) s) := by
    intro s hs
    cases s with
    | zero =>
      simp only [continuousPrevious]
      exact (good_const (α := α) (U := interior X) 0)
    | succ k => simpa [continuousPrevious] using hpad k (by omega)
  have hscore : Good (interior X) (fun a => continuousScore T (fun s => f s a) t) := by
    unfold continuousScore
    exact (good_sum (Finset.range t) fun s hs =>
      (hprev s (by simp at hs; omega)).add (hpad s (by simpa using hs))).neg
  exact good_correction hX hscore (hprev t le_rfl) (1/10)

end dens

end MinimaxAltRegret.Main.DGood

namespace MinimaxAltRegret.Main

open DGood

theorem sampledRun_expectation_aux {d T : ℕ} (hd : 0 < d) (hT : 0 < T) {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Set (Point d)}
    (hX : convexBody X) {f : ℕ → Ω → Point d → ℝ} {x : ℕ → Ω → X}
    (run : SampledRun μ X T f x) (t : ℕ) (ht : t ≤ T) (h : Ω → Point d → ℝ)
    (hmeas : ∀ y, Measurable[run.before t] (fun ω => h ω y))
    (hcont : ∀ ω, ContinuousOn (h ω) (interior X)) (C : ℝ)
    (hbd : ∀ ω, ∀ y ∈ X, |h ω y| ≤ C) :
    Integrable (fun ω => h ω (x t ω).val) μ ∧
    Integrable (fun ω => ∫ y, continuousDensity X T (fun s => f s ω) t y * h ω y
      ∂bodyMeasure X) μ ∧
    ∫ ω, h ω (x t ω).val ∂μ =
      ∫ ω, ∫ y, continuousDensity X T (fun s => f s ω) t y * h ω y ∂bodyMeasure X ∂μ := by
  classical
  have hm : run.before t ≤ ‹MeasurableSpace Ω› := run.before.le t
  have hXc : Convex ℝ X := hX.2.1
  have hU : IsOpen (interior X) := isOpen_interior
  have hgood : ∀ s < t, @Good Ω (run.before t) d (interior X) (f s) := fun s hs =>
    @good_of_cont Ω (run.before t) d (interior X) hU (f s)
      (fun y => (measurable_pi_apply y).comp (run.past_losses t ht s hs))
      (fun ω => ((run.losses ω) s (by omega)).1.continuousOn_interior)
  obtain ⟨Φp, hΦp, ep⟩ := @good_density Ω (run.before t) d X hXc T t f hgood
  obtain ⟨Φh, hΦh, eh⟩ := @good_of_cont Ω (run.before t) d (interior X) hU h hmeas hcont
  set p : Ω → Point d → ℝ := fun ω => continuousDensity X T (fun s => f s ω) t with hpdef
  have hp0 : ∀ ω, ∀ y ∈ X, 0 ≤ p ω y := fun ω y hy =>
    (proposition_C_1 d T hd hT X hX _ (run.losses ω) t ht).1.2.1 y hy
  obtain ⟨y0, hy0⟩ := hX.2.2
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbd (nonempty_of_isProbabilityMeasure μ).some y0 (interior_subset hy0))
  let P : Ω × Point d → ℝ := fun z => max (Φp z) 0
  let g : Ω × Point d → ℝ := fun z => max (-C) (min C (Φh z))
  have hPU : ∀ ω, ∀ y ∈ interior X, P (ω, y) = p ω y := by
    intro ω y hy
    simp only [P, ← ep ω y hy]
    exact max_eq_left (hp0 ω y (interior_subset hy))
  have hgU : ∀ ω, ∀ y ∈ interior X, g (ω, y) = h ω y := by
    intro ω y hy
    have := abs_le.mp (hbd ω y (interior_subset hy))
    simp only [g, ← eh ω y hy]
    rw [min_eq_right this.2, max_eq_right this.1]
  have hPm : @Measurable (Ω × Point d) ℝ (@Prod.instMeasurableSpace Ω (Point d) (run.before t) _)
      _ P := hΦp.max measurable_const
  have hgm : @Measurable (Ω × Point d) ℝ (@Prod.instMeasurableSpace Ω (Point d) (run.before t) _)
      _ g := measurable_const.max (measurable_const.min hΦh)
  have hgb : ∀ z, |g z| ≤ C := by
    intro z
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hbody := body_eq_interior hXc
  have : IsFiniteMeasure (bodyMeasure X) := by
    unfold bodyMeasure
    exact isFiniteMeasure_restrict.2 hX.1.measure_lt_top.ne
  have hinner : ∀ ω B, ∫⁻ y in B, ENNReal.ofReal (p ω y) ∂bodyMeasure X =
      ∫⁻ y in B, ENNReal.ofReal (P (ω, y)) ∂bodyMeasure X := by
    intro ω B
    apply lintegral_congr_ae
    apply ae_restrict_of_ae
    rw [hbody]
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    rw [hPU ω y hy]
  set xv : Ω → Point d := fun ω => (x t ω).val with hxvdef
  have hxv : Measurable xv := measurable_subtype_coe.comp (run.actions_measurable t ht)
  have hrect : ∀ E B, MeasurableSet[run.before t] E → MeasurableSet B →
      μ (E ∩ xv ⁻¹' B) = ∫⁻ a in E, ∫⁻ y in B, ENNReal.ofReal (P (a, y)) ∂bodyMeasure X ∂μ := by
    intro E B hE hB
    have := run.sampling t ht E hE B hB
    refine this.trans ?_
    congr 1
    funext ω
    exact hinner ω B
  obtain ⟨hint, heq⟩ := DCore.core2 hm (bodyMeasure X) xv hxv P hPm
    (fun z => le_max_right _ _) hrect g hgm C hgb
  -- a.s. the action is interior
  have hae : ∀ᵐ ω ∂μ, xv ω ∈ interior X := by
    have h0 := run.sampling t ht Set.univ MeasurableSet.univ _ hU.measurableSet.compl
    have hz : (bodyMeasure X).restrict (interior X)ᶜ = 0 := by
      rw [Measure.restrict_eq_zero, hbody, Measure.restrict_apply hU.measurableSet.compl,
        Set.compl_inter_self, measure_empty]
    rw [hz] at h0
    simp only [lintegral_zero_measure, lintegral_zero, Set.univ_inter] at h0
    rw [ae_iff]
    simpa [xv] using h0
  have hfun : (fun a => ∫ y, P (a, y) * g (a, y) ∂bodyMeasure X) =
      (fun a => ∫ y, p a y * h a y ∂bodyMeasure X) := by
    funext a
    rw [hbody]
    exact setIntegral_congr_fun hU.measurableSet (fun y hy => by rw [hPU a y hy, hgU a y hy])
  have hcomp : (fun ω => g (ω, xv ω)) =ᵐ[μ] (fun ω => h ω (x t ω).val) := by
    filter_upwards [hae] with ω hω
    exact hgU ω _ hω
  have hπ : @Measurable Ω (Ω × Point d) _
      (@Prod.instMeasurableSpace Ω (Point d) (run.before t) _) (fun ω => (ω, xv ω)) :=
    Measurable.prodMk (measurable_id'' hm) hxv
  have hgint : Integrable (fun ω => g (ω, xv ω)) μ := by
    refine Integrable.of_bound (hgm.comp hπ).aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hgb (ω, xv ω)
  refine ⟨hgint.congr hcomp, ?_, ?_⟩
  · rw [← hfun]; exact hint
  · rw [← integral_congr_ae hcomp, heq, hfun]

end MinimaxAltRegret.Main

open MinimaxAltRegret.Main in
theorem solution {d T : ℕ} (hd : 0 < d) (hT : 0 < T) {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Set (Point d)}
    (hX : convexBody X) {f : ℕ → Ω → Point d → ℝ} {x : ℕ → Ω → X}
    (run : SampledRun μ X T f x) (t : ℕ) (ht : t ≤ T) (h : Ω → Point d → ℝ)
    (hmeas : ∀ y, Measurable[run.before t] (fun ω => h ω y))
    (hcont : ∀ ω, ContinuousOn (h ω) (interior X)) (C : ℝ)
    (hbd : ∀ ω, ∀ y ∈ X, |h ω y| ≤ C) :
    Integrable (fun ω => h ω (x t ω).val) μ ∧
    Integrable (fun ω => ∫ y, continuousDensity X T (fun s => f s ω) t y * h ω y
      ∂bodyMeasure X) μ ∧
    ∫ ω, h ω (x t ω).val ∂μ =
      ∫ ω, ∫ y, continuousDensity X T (fun s => f s ω) t y * h ω y ∂bodyMeasure X ∂μ :=
  sampledRun_expectation_aux hd hT hX run t ht h hmeas hcont C hbd
