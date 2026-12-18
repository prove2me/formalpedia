-- Prove2me | solution 2 for UnanimousConsent.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:35:00.210477+00:00
-- url     : https://prove2.me/submissions/130efcf1-fad5-4741-a810-e6e150535dd6

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
import Definitions.hex_f0.hex_36.Def_UnanimousConsent_RichAction
import Theorems.hex_2d.hex_83.Thm_ProbabilityMeasureSpace_secondCountableTopology

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UnanimousConsent
namespace PostLib

lemma meas_toMeasure : Measurable (fun ψ : Posterior => (ψ : Measure ℝ)) := measurable_subtype_coe

lemma meas_eval {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun ψ : Posterior => (ψ : Measure ℝ) B) :=
  (Measure.measurable_coe hB).comp meas_toMeasure

lemma eq_of_Iic_rat {φ ψ : Posterior}
    (h : ∀ q : ℚ, (φ : Measure ℝ) (Iic (q:ℝ)) = (ψ : Measure ℝ) (Iic q)) : φ = ψ := by
  apply Subtype.ext
  change (φ : Measure ℝ) = (ψ : Measure ℝ)
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
    Real.isPiSystem_Iic_rat ?_ (by simp)
  intro s hs
  simp only [mem_iUnion, mem_singleton_iff] at hs
  obtain ⟨q, rfl⟩ := hs
  exact h q

instance : MeasurableSingletonClass Posterior := ⟨fun ψ => by
  have e : ({ψ} : Set Posterior) =
      ⋂ q : ℚ, {φ : Posterior | (φ : Measure ℝ) (Iic (q:ℝ)) = (ψ : Measure ℝ) (Iic q)} := by
    ext φ
    simp only [mem_singleton_iff, mem_iInter, mem_setOf_eq]
    constructor
    · rintro rfl q; rfl
    · exact eq_of_Iic_rat
  rw [e]
  exact MeasurableSet.iInter fun q => meas_eval measurableSet_Iic (measurableSet_singleton _)⟩

lemma intg_bdd (ψ : Posterior) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    Integrable h (ψ : Measure ℝ) :=
  Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

lemma int_eq_lint (ψ : Posterior) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂(ψ : Measure ℝ) = (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal :=
  integral_eq_lintegral_pos_part_sub_lintegral_neg_part (intg_bdd ψ hh hb)

lemma meas_int {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    Measurable (fun ψ : Posterior => ∫ x, h x ∂(ψ : Measure ℝ)) := by
  have e : (fun ψ : Posterior => ∫ x, h x ∂(ψ : Measure ℝ)) = fun (ψ : Posterior) =>
      (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal := funext fun ψ => int_eq_lint ψ hh hb
  rw [e]
  refine Measurable.sub ?_ ?_
  · exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh)).comp
      meas_toMeasure).ennreal_toReal
  · exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh.neg)).comp
      meas_toMeasure).ennreal_toReal

/-- the pooled (unnormalized) measure of the posteriors in `A`. -/
noncomputable def pool (τ : Measure Posterior) (A : Set Posterior) : Measure ℝ :=
  Measure.join ((τ.restrict A).map (fun ψ : Posterior => (ψ : Measure ℝ)))

lemma pool_apply (τ : Measure Posterior) (A : Set Posterior) {B : Set ℝ} (hB : MeasurableSet B) :
    pool τ A B = ∫⁻ ψ in A, (ψ : Measure ℝ) B ∂τ := by
  rw [pool, Measure.join_apply hB, lintegral_map (Measure.measurable_coe hB) meas_toMeasure]

lemma pool_lint (τ : Measure Posterior) (A : Set Posterior) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(pool τ A) = ∫⁻ ψ in A, ∫⁻ x, f x ∂(ψ : Measure ℝ) ∂τ := by
  rw [pool, Measure.lintegral_join hf.aemeasurable,
    lintegral_map (Measure.measurable_lintegral hf) meas_toMeasure]

lemma pool_univ (τ : Measure Posterior) (A : Set Posterior) : pool τ A univ = τ A := by
  rw [pool_apply τ A MeasurableSet.univ]
  simp

instance (τ : Measure Posterior) [IsFiniteMeasure τ] (A : Set Posterior) :
    IsFiniteMeasure (pool τ A) := ⟨by rw [pool_univ]; exact measure_lt_top _ _⟩

lemma lint_le (ψ : Posterior) {h : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    ∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ) ≤ ENNReal.ofReal C := by
  calc ∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ) ≤ ∫⁻ _, ENNReal.ofReal C ∂(ψ : Measure ℝ) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb x))
    _ = ENNReal.ofReal C := by simp

lemma pool_int (τ : Measure Posterior) [IsFiniteMeasure τ] (A : Set Posterior)
    {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂(pool τ A) = ∫ ψ in A, ∫ x, h x ∂(ψ : Measure ℝ) ∂τ := by
  have hint : Integrable h (pool τ A) :=
    Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  have hbn : ∀ x, |-h x| ≤ C := fun x => by rw [abs_neg]; exact hb x
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    pool_lint τ A (f := fun x => ENNReal.ofReal (h x)) (ENNReal.measurable_ofReal.comp hh),
    pool_lint τ A (f := fun x => ENNReal.ofReal (-h x)) (ENNReal.measurable_ofReal.comp hh.neg)]
  have m1 : Measurable (fun ψ : Posterior => ∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh)).comp meas_toMeasure
  have m2 : Measurable (fun ψ : Posterior => ∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh.neg)).comp meas_toMeasure
  have i1 : Integrable (fun ψ : Posterior =>
      (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal) (τ.restrict A) :=
    Integrable.of_bound m1.ennreal_toReal.aestronglyMeasurable (C ⊔ 0) (ae_of_all _ fun ψ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      calc _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
              (lint_le ψ hb)
        _ ≤ C ⊔ 0 := by rw [ENNReal.toReal_ofReal'])
  have i2 : Integrable (fun ψ : Posterior =>
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal) (τ.restrict A) :=
    Integrable.of_bound m2.ennreal_toReal.aestronglyMeasurable (C ⊔ 0) (ae_of_all _ fun ψ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      calc _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
              (lint_le ψ hbn)
        _ ≤ C ⊔ 0 := by rw [ENNReal.toReal_ofReal'])
  have e : (fun ψ : Posterior => ∫ x, h x ∂(ψ : Measure ℝ)) = fun (ψ : Posterior) =>
      (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal := funext fun ψ => int_eq_lint ψ hh hb
  rw [e, integral_sub i1 i2, integral_toReal m1.aemeasurable, integral_toReal m2.aemeasurable]
  · exact ae_of_all _ fun ψ => (lint_le ψ hbn).trans_lt ENNReal.ofReal_lt_top
  · exact ae_of_all _ fun ψ => (lint_le ψ hb).trans_lt ENNReal.ofReal_lt_top


instance : SecondCountableTopology Posterior :=
  ProbabilityMeasureSpace.secondCountableTopology (X := ℝ)

lemma realizable_ae (τ : Measure Posterior) : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ :=
  Measure.support_mem_ae

lemma pool_le (τ : Measure Posterior) (A : Set Posterior) : pool τ A ≤ pool τ univ := by
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [pool_apply τ A hB, pool_apply τ univ hB, Measure.restrict_univ]
  exact setLIntegral_le_lintegral _ _

lemma pool_add (τ : Measure Posterior) {A : Set Posterior} (hA : MeasurableSet A) :
    pool τ A + pool τ Aᶜ = pool τ univ := by
  ext B hB
  rw [Measure.add_apply, pool_apply τ A hB, pool_apply τ Aᶜ hB, pool_apply τ univ hB,
    Measure.restrict_univ, lintegral_add_compl _ hA]

lemma pool_eq_G {G : Measure ℝ} [IsFiniteMeasure G] {τ : Measure Posterior} (hτ : IsTest G τ) :
    pool τ univ = G := by
  have := hτ.1
  ext B hB
  rw [pool_apply τ univ hB, Measure.restrict_univ]
  have h2 := hτ.2 B hB
  have hint : Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real B) τ :=
    Integrable.of_bound (meas_eval hB).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun ψ => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [← ENNReal.ofReal_toReal (measure_ne_top G B), ← measureReal_def, ← h2,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ψ => measureReal_nonneg)]
  congr 1; funext ψ
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma ae_post_Θ {G : Measure ℝ} [IsFiniteMeasure G] {τ : Measure Posterior} (hτ : IsTest G τ)
    (hG : G stateSpaceᶜ = 0) : ∀ᵐ ψ : Posterior ∂τ, (ψ : Measure ℝ) stateSpaceᶜ = 0 := by
  have hm : MeasurableSet (stateSpaceᶜ : Set ℝ) := measurableSet_Icc.compl
  have h0 : ∫⁻ ψ : Posterior, (ψ : Measure ℝ) stateSpaceᶜ ∂τ = 0 := by
    rw [← Measure.restrict_univ (μ := τ), ← pool_apply τ univ hm, pool_eq_G hτ, hG]
  exact (lintegral_eq_zero_iff (meas_eval hm)).mp h0


/-- normalized pooled posterior (default `d` if the mass is zero). -/
noncomputable def npool (τ : Measure Posterior) [IsFiniteMeasure τ] (S : Set Posterior)
    (d : Posterior) : Posterior :=
  if h : τ S ≠ 0 then ⟨(τ S)⁻¹ • pool τ S, ⟨by
    rw [Measure.smul_apply, pool_univ, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩
  else d

lemma npool_coe (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S ≠ 0) : (npool τ S d : Measure ℝ) = (τ S)⁻¹ • pool τ S := by
  simp [npool, h]

lemma npool_null {G : Measure ℝ} [IsFiniteMeasure G] (τ : Measure Posterior) [IsFiniteMeasure τ]
    (hτ : IsTest G τ) {S : Set Posterior} (d : Posterior) (h : τ S ≠ 0) {B : Set ℝ}
    (hB : G B = 0) : (npool τ S d : Measure ℝ) B = 0 := by
  rw [npool_coe τ d h, Measure.smul_apply]
  have : pool τ S B = 0 := measure_mono_null_of_le (pool_le τ S) (by rw [pool_eq_G hτ]; exact hB)
  simp [this]
where
  measure_mono_null_of_le {μ ν : Measure ℝ} (hle : μ ≤ ν) {B : Set ℝ} (hB : ν B = 0) : μ B = 0 :=
    le_antisymm ((Measure.le_iff'.mp hle B).trans hB.le) (zero_le)

lemma npool_int (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(npool τ S d : Measure ℝ) =
      (τ.real S)⁻¹ * ∫ ψ in S, ∫ x, f x ∂(ψ : Measure ℝ) ∂τ := by
  rw [npool_coe τ d h, integral_smul_measure, pool_int τ S hf hb, ENNReal.toReal_inv,
    smul_eq_mul, measureReal_def]

lemma npool_real (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S ≠ 0) (B : Set ℝ) :
    τ.real S * (npool τ S d : Measure ℝ).real B = (pool τ S).real B := by
  rw [measureReal_def, measureReal_def, npool_coe τ d h, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ← mul_assoc, ← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel h (measure_ne_top _ _), ENNReal.toReal_one, one_mul, measureReal_def]

lemma two_int {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (x y : Posterior) (f : Posterior → ℝ) :
    ∫ ψ, f ψ ∂(a • Measure.dirac x + b • Measure.dirac y) = a.toReal * f x + b.toReal * f y := by
  have i1 : Integrable f (a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ha
  have i2 : Integrable f (b • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure hb
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, smul_eq_mul, smul_eq_mul]

lemma two_supp (a b : ℝ≥0∞) (x y : Posterior) :
    realizable (a • Measure.dirac x + b • Measure.dirac y) ⊆ {x, y} := by
  apply Measure.support_subset_of_isClosed (Set.toFinite _).isClosed
  rw [mem_ae_iff]
  have hm : MeasurableSet ({x, y} : Set Posterior)ᶜ := (Set.toFinite _).measurableSet.compl
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hm,
    Measure.dirac_apply' _ hm]
  simp

end PostLib
end UnanimousConsent
namespace UCAcc

/-- Acceptance intersection lemma. -/
lemma upset_mass {F : Measure ℝ} [IsFiniteMeasure F] {Λ L : Set ℝ} (hΛ : F Λᶜ = 0)
    (hLΛ : L ⊆ Λ) (hup : ∀ l ∈ L, ∀ l' ∈ Λ, l ≤ l' → l' ∈ L) {r : ℝ} (hrΛ : r ≤ F.real Λ)
    (hr : ∀ x ∈ Λ \ L, r ≤ F.real (Ioi x)) : r ≤ F.real L := by
  set D := Λ \ L with hD
  have key : ∀ s : ℝ, (∀ l ∈ Λ, s < l → l ∈ L) → F.real (Ioi s) ≤ F.real L := by
    intro s hs
    calc F.real (Ioi s) = F.real (Ioi s ∩ Λ) := by
          rw [measureReal_def, measureReal_def, measure_inter_conull hΛ]
      _ ≤ F.real L := measureReal_mono (fun l hl => hs l hl.2 hl.1)
  have key2 : ∀ s : ℝ, (∀ l ∈ Λ, s ≤ l → l ∈ L) → F.real (Ici s) ≤ F.real L := by
    intro s hs
    calc F.real (Ici s) = F.real (Ici s ∩ Λ) := by
          rw [measureReal_def, measureReal_def, measure_inter_conull hΛ]
      _ ≤ F.real L := measureReal_mono (fun l hl => hs l hl.2 hl.1)
  rcases D.eq_empty_or_nonempty with hDe | hDne
  · have : L = Λ := by
      apply Subset.antisymm hLΛ; intro l hl
      by_contra h; exact (hDe ▸ (show l ∈ D from ⟨hl, h⟩) : l ∈ (∅ : Set ℝ))
    rw [this]; exact hrΛ
  by_cases hbdd : BddAbove D
  · set s := sSup D
    by_cases hsD : s ∈ D
    · refine (hr s hsD).trans (key s fun l hl hsl => ?_)
      by_contra h
      exact not_le.mpr hsl (le_csSup hbdd ⟨hl, h⟩)
    · obtain ⟨x, _, hx, hxD⟩ := exists_seq_tendsto_sSup hDne hbdd
      have hlt : ∀ n, x n < s := fun n =>
        lt_of_le_of_ne (le_csSup hbdd (hxD n)) (fun h => hsD (h ▸ hxD n))
      -- `Ioi (x n)` decreases to `Ici s` along a subsequence; use the limit inequality
      have hlim : Tendsto (fun n => F.real (Ioi (x n))) atTop (𝓝 (F.real (Ici s))) := by
        -- monotone x, so Ioi (x n) antitone
        have hmono : Antitone (fun n => Ioi (x n)) := fun a b hab => Ioi_subset_Ioi (‹Monotone x› hab)
        have hinter : (⋂ n, Ioi (x n)) = Ici s := by
          ext l; simp only [mem_iInter, mem_Ioi, mem_Ici]
          constructor
          · intro h; exact le_of_tendsto' hx (fun n => (h n).le)
          · intro h n; exact lt_of_lt_of_le (hlt n) h
        have := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ioi.nullMeasurableSet)
          hmono ⟨0, measure_ne_top _ _⟩
        rw [hinter] at this
        simpa [Function.comp_def, measureReal_def] using
          (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
      refine (ge_of_tendsto' hlim (fun n => hr (x n) (hxD n))).trans ?_
      exact key2 s fun l hl hsl => by
          by_contra h
          have : l ≤ s := le_csSup hbdd ⟨hl, h⟩
          exact hsD (le_antisymm this hsl ▸ ⟨hl, h⟩)
  · -- `D` unbounded: `r ≤ 0`
    have hex : ∀ n : ℕ, ∃ x ∈ D, (n : ℝ) ≤ x := by
      intro n; by_contra h; push Not at h; exact hbdd ⟨n, fun x hx => (h x hx).le⟩
    choose x hxD hxn using hex
    have hlim : Tendsto (fun n : ℕ => F.real (Ioi (n : ℝ))) atTop (𝓝 0) := by
      have hmono : Antitone (fun n : ℕ => Ioi (n : ℝ)) := fun a b hab =>
        Ioi_subset_Ioi (by exact_mod_cast hab)
      have hinter : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := by
        ext l; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
        obtain ⟨n, hn⟩ := exists_nat_ge l; exact ⟨n, hn⟩
      have := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ioi.nullMeasurableSet)
        hmono ⟨0, measure_ne_top _ _⟩
      rw [hinter, measure_empty] at this
      simpa [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    have : r ≤ 0 := ge_of_tendsto' hlim (fun n =>
      (hr (x n) (hxD n)).trans (measureReal_mono (Ioi_subset_Ioi (hxn n)) (measure_ne_top _ _)))
    exact this.trans measureReal_nonneg

end UCAcc

namespace UnanimousConsent
namespace T1
open PostLib

lemma ind_bdd {h : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ θ ∈ stateSpace, |h θ| ≤ C) (x : ℝ) :
    |stateSpace.indicator h x| ≤ C := by
  by_cases hx : x ∈ stateSpace
  · rw [indicator_of_mem hx]; exact hC x hx
  · rw [indicator_of_notMem hx]; simpa using hC0

lemma int_ind (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) (h : ℝ → ℝ) :
    ∫ x, h x ∂(ψ : Measure ℝ) = ∫ x, stateSpace.indicator h x ∂(ψ : Measure ℝ) := by
  apply integral_congr_ae
  have : ∀ᵐ x ∂(ψ : Measure ℝ), x ∈ stateSpace := by rw [ae_iff]; exact hψ
  filter_upwards [this] with x hx
  rw [indicator_of_mem hx]

variable (E : Env) (hE : E.Standing)
include hE

lemma Cu_spec : ∃ C, 0 ≤ C ∧ ∀ θ ∈ stateSpace, |E.u θ| ≤ C := by
  obtain ⟨C, hC⟩ := hE.u_bdd
  obtain ⟨θ, hθ, _⟩ := hE.u_neg
  exact ⟨C, (abs_nonneg _).trans (hC θ hθ), hC⟩

lemma Cv_spec : ∃ C, 0 ≤ C ∧ ∀ θ ∈ stateSpace, ∀ l ∈ E.Λ, |E.v θ l| ≤ C := by
  obtain ⟨C, hC⟩ := hE.v_bdd
  by_cases hΛ : E.Λ.Nonempty
  · obtain ⟨l, hl⟩ := hΛ
    obtain ⟨θ, hθ, _⟩ := hE.v_neg l hl
    exact ⟨C, (abs_nonneg _).trans (hC θ hθ l hl), hC⟩
  · refine ⟨0, le_rfl, fun θ _ l hl => absurd ⟨l, hl⟩ hΛ⟩

lemma vl_meas (l : ℝ) : Measurable (fun θ => E.v θ l) :=
  hE.v_meas.comp (measurable_id.prodMk measurable_const)

/-- acceptance is an up-set. -/
lemma acc_up (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) {l l' : ℝ} (hl : l ∈ E.Λ)
    (hl' : l' ∈ E.Λ) (hle : l ≤ l') (h : 0 ≤ agentGain E.v l ψ) : 0 ≤ agentGain E.v l' ψ := by
  obtain ⟨C, hC0, hC⟩ := Cv_spec E hE
  unfold agentGain at *
  rw [int_ind ψ hψ] at h ⊢
  refine h.trans (integral_mono (intg_bdd ψ ((vl_meas E hE l).indicator measurableSet_Icc)
    (ind_bdd hC0 fun θ hθ => hC θ hθ l hl))
    (intg_bdd ψ ((vl_meas E hE l').indicator measurableSet_Icc)
    (ind_bdd hC0 fun θ hθ => hC θ hθ l' hl')) fun x => ?_)
  by_cases hx : x ∈ stateSpace
  · simp only [indicator_of_mem hx]
    exact (hE.v_strictMono x hx).monotoneOn hl hl' hle
  · simp [indicator_of_notMem hx]


omit hE in
lemma q_nonneg (ψ : Posterior) : 0 ≤ acceptProb E ψ := measureReal_nonneg

section trust
variable {τ : Measure Posterior} {P : Set Posterior} (htr : E.IsTrustworthy τ P)
include htr
omit hE

lemma tr2 {ψ : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∈ P) :
    0 ≤ meanPayoff E.u ψ * acceptProb E ψ := by
  have := htr ψ hR ψ hR
  simp only [deviation, onPath, indicator_of_mem hP] at this
  exact (le_max_left _ _).trans this

lemma tr3 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∈ P) (hm : 0 < meanPayoff E.u ψ)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : acceptProb E ψt ≤ acceptProb E ψ := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_mem hP, indicator_of_mem hPt] at this
  exact le_of_mul_le_mul_left ((le_max_right _ _).trans this) hm

lemma tr4 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∉ P)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : meanPayoff E.u ψ * acceptProb E ψt ≤ 0 := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_notMem hP, indicator_of_mem hPt] at this
  exact (le_max_right _ _).trans this

lemma off_A {ψ : Posterior} (hR : ψ ∈ realizable τ) (hm : ψ ∈ P → meanPayoff E.u ψ ≤ 0) :
    onPath (meanPayoff E.u) (acceptProb E) P ψ = 0 := by
  by_cases hP : ψ ∈ P
  · have h1 := tr2 E htr hR hP
    have h2 := hm hP
    have h3 := q_nonneg E ψ
    simp only [onPath, indicator_of_mem hP]
    nlinarith
  · simp [onPath, indicator_of_notMem hP]

end trust


/-- the uninformative outcome with no proposals. -/
lemma trivial_outcome :
    ∃ τ' P', E.IsFeasibleOutcome τ' P' ∧ IsBinary τ' ∧ (P' ∩ realizable τ').encard ≤ 1 ∧
      E.value τ' P' = 0 := by
  have := hE.G_prob
  let ψG : Posterior := ⟨E.G, hE.G_prob⟩
  refine ⟨Measure.dirac ψG, ∅, ⟨⟨inferInstance, fun B _ => ?_⟩, MeasurableSet.empty, ?_⟩, ?_, ?_, ?_⟩
  · rw [integral_dirac]; rfl
  · intro ψ _ ψt _
    simp [deviation, onPath]
  · have h := two_supp 1 0 ψG ψG
    simp only [one_smul, zero_smul, add_zero, insert_eq_of_mem, mem_singleton_iff] at h
    unfold IsBinary
    calc (realizable (Measure.dirac ψG)).encard ≤ ({ψG} : Set Posterior).encard :=
          Set.encard_le_encard h
      _ = 1 := Set.encard_singleton _
      _ ≤ 2 := by norm_num
  · simp
  · simp [Env.value, valueWith, onPath]


omit hE in
lemma int_abs_le (ψ : Posterior) {f : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(ψ : Measure ℝ)| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := (ψ : Measure ℝ)) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  simpa [Real.norm_eq_abs] using this

omit hE in
lemma npool_default (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S = 0) : npool τ S d = d := by simp [npool, h]

theorem t1_core (τ : Measure Posterior) (P : Set Posterior) (h : E.IsFeasibleOutcome τ P) :
    ∃ τ' P', E.IsFeasibleOutcome τ' P' ∧ IsBinary τ' ∧ (P' ∩ realizable τ').encard ≤ 1 ∧
      E.value τ P ≤ E.value τ' P' := by
  obtain ⟨hτ, hP, htr⟩ := h
  have := hτ.1
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  have hut : Measurable (stateSpace.indicator E.u) := hE.u_meas.indicator measurableSet_Icc
  have hutb : ∀ x, |stateSpace.indicator E.u x| ≤ Cu := ind_bdd hCu0 hCu
  set mt : Posterior → ℝ := fun ψ => ∫ x, stateSpace.indicator E.u x ∂(ψ : Measure ℝ) with hmt_def
  have hmt : Measurable mt := meas_int hut hutb
  have hmti : Integrable mt τ := Integrable.of_bound hmt.aestronglyMeasurable Cu
    (ae_of_all _ fun ψ => by rw [Real.norm_eq_abs]; exact int_abs_le ψ hutb)
  have hΘc : MeasurableSet (stateSpaceᶜ : Set ℝ) := measurableSet_Icc.compl
  set A : Set Posterior := P ∩ {ψ | 0 < mt ψ} ∩ {ψ : Posterior | (ψ : Measure ℝ) stateSpaceᶜ = 0}
    with hA_def
  have hA : MeasurableSet A := (hP.inter (measurableSet_lt measurable_const hmt)).inter
    (meas_eval hΘc (measurableSet_singleton 0))
  have hm_eq : ∀ ψ : Posterior, (ψ : Measure ℝ) stateSpaceᶜ = 0 → meanPayoff E.u ψ = mt ψ :=
    fun ψ hψ => int_ind ψ hψ E.u
  have hgood : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ ∧ (ψ : Measure ℝ) stateSpaceᶜ = 0 :=
    (realizable_ae τ).and (ae_post_Θ hτ hE.G_supp)
  have hoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A →
      onPath (meanPayoff E.u) (acceptProb E) P ψ = 0 := by
    intro ψ hR hΘ hnA
    apply off_A E htr hR
    intro hPψ; rw [hm_eq ψ hΘ]; by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
  obtain ⟨τ0, P0, h0f, h0b, h0e, h0v⟩ := trivial_outcome E hE
  by_cases hmain : ∃ ψs ∈ A, ψs ∈ realizable τ ∧ 0 < acceptProb E ψs ∧ τ A ≠ 0
  swap
  · refine ⟨τ0, P0, h0f, h0b, h0e, ?_⟩
    rw [h0v]
    have : E.value τ P = 0 := by
      unfold Env.value valueWith
      by_cases hτA : τ A = 0
      · apply integral_eq_zero_of_ae
        have hAc : ∀ᵐ ψ ∂τ, ψ ∉ A := measure_eq_zero_iff_ae_notMem.mp hτA
        filter_upwards [hgood, hAc] with ψ hg hnA
        exact hoff ψ hg.1 hg.2 hnA
      · apply integral_eq_zero_of_ae
        filter_upwards [hgood] with ψ hg
        by_cases hψA : ψ ∈ A
        · have hq0 : acceptProb E ψ = 0 := by
            by_contra hq
            exact hmain ⟨ψ, hψA, hg.1, lt_of_le_of_ne (q_nonneg E ψ) (Ne.symm hq), hτA⟩
          simp [onPath, indicator_of_mem hψA.1.1, hq0]
        · exact hoff ψ hg.1 hg.2 hψA
    rw [this]
  obtain ⟨ψs, hψsA, hψsR, hqs, hτA⟩ := hmain
  have hqc : ∀ ψ ∈ A, ψ ∈ realizable τ → acceptProb E ψ = acceptProb E ψs := by
    intro ψ hψA hψR
    have m1 : 0 < meanPayoff E.u ψ := by rw [hm_eq ψ hψA.2]; exact hψA.1.2
    have m2 : 0 < meanPayoff E.u ψs := by rw [hm_eq ψs hψsA.2]; exact hψsA.1.2
    exact le_antisymm (tr3 E htr hψsR hψsA.1.1 m2 hψR hψA.1.1)
      (tr3 E htr hψR hψA.1.1 m1 hψsR hψsA.1.1)
  have hmoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A → mt ψ ≤ 0 := by
    intro ψ hR hΘ hnA
    by_cases hPψ : ψ ∈ P
    · by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
    · have := tr4 E htr hR hPψ hψsR hψsA.1.1
      rw [hm_eq ψ hΘ] at this
      by_contra hc; push Not at hc; nlinarith
  have hval : E.value τ P = acceptProb E ψs * ∫ ψ in A, mt ψ ∂τ := by
    unfold Env.value valueWith
    rw [← integral_const_mul, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hgood] with ψ hg
    by_cases hψA : ψ ∈ A
    · rw [indicator_of_mem hψA]
      simp only [onPath, indicator_of_mem hψA.1.1]
      rw [hqc ψ hψA hg.1, hm_eq ψ hg.2]; ring
    · rw [indicator_of_notMem hψA]; exact hoff ψ hg.1 hg.2 hψA
  set ψ1 := npool τ A ψs with hψ1_def
  set ψ0 := npool τ Aᶜ ψ1 with hψ0_def
  have hψ1Θ : (ψ1 : Measure ℝ) stateSpaceᶜ = 0 := npool_null τ hτ _ hτA hE.G_supp
  have hτAr : 0 < τ.real A := ENNReal.toReal_pos hτA (measure_ne_top _ _)
  have hmψ1 : meanPayoff E.u ψ1 = (τ.real A)⁻¹ * ∫ ψ in A, mt ψ ∂τ := by
    rw [hm_eq ψ1 hψ1Θ]; exact npool_int τ ψs hτA hut hutb
  have hIA : 0 < ∫ ψ in A, mt ψ ∂τ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hmti.integrableOn]
    · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hτA)
        (measure_mono fun ψ hψ => ⟨hψ.1.2.ne', hψ⟩)
    · filter_upwards [ae_restrict_mem hA] with ψ hψ using hψ.1.2.le
  have hm1pos : 0 < meanPayoff E.u ψ1 := by rw [hmψ1]; positivity
  -- acceptance
  set L : Set ℝ := {l | l ∈ E.Λ ∧ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v l ψ} with hL_def
  have hL : acceptProb E ψs ≤ E.F.real L := by
    refine UCAcc.upset_mass (F := E.F) (L := L) hE.F_supp (fun l hl => hl.1)
      (fun l hl l' hl' hle => ⟨hl', fun ψ hψA hψR =>
        acc_up E hE ψ hψA.2 hl.1 hl' hle (hl.2 ψ hψA hψR)⟩)
      (measureReal_mono (fun l hl => hl.1) (measure_ne_top _ _)) ?_
    intro x hx
    have hxL : ¬ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v x ψ := fun h => hx.2 ⟨hx.1, h⟩
    push Not at hxL
    obtain ⟨ψ, hψA, hψR, hneg⟩ := hxL
    rw [← hqc ψ hψA hψR]
    refine measureReal_mono (fun l hl => ?_) (measure_ne_top _ _)
    by_contra hlx
    exact absurd (acc_up E hE ψ hψA.2 hl.1 hx.1 (not_lt.mp hlx) hl.2) (not_le.mpr hneg)
  have hLacc : L ⊆ {l | l ∈ E.Λ ∧ 0 ≤ agentGain E.v l ψ1} := by
    intro l hl
    refine ⟨hl.1, ?_⟩
    obtain ⟨Cv, hCv0, hCv⟩ := Cv_spec E hE
    unfold agentGain
    rw [int_ind ψ1 hψ1Θ, npool_int τ ψs hτA (f := stateSpace.indicator (fun θ => E.v θ l))
      ((vl_meas E hE l).indicator measurableSet_Icc)
      (ind_bdd hCv0 fun θ hθ => hCv θ hθ l hl.1)]
    apply mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA] with ψ hg hψA
    rw [← int_ind ψ hg.2]; exact hl.2 ψ hψA hg.1
  have hq1 : acceptProb E ψs ≤ acceptProb E ψ1 :=
    hL.trans (measureReal_mono hLacc (measure_ne_top _ _))
  have hm0 : τ Aᶜ ≠ 0 → meanPayoff E.u ψ0 ≤ 0 := by
    intro h
    have hψ0Θ : (ψ0 : Measure ℝ) stateSpaceᶜ = 0 := npool_null τ hτ ψ1 h hE.G_supp
    rw [hm_eq ψ0 hψ0Θ, hmt_def]
    simp only
    rw [npool_int τ ψ1 h hut hutb]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg)
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA.compl] with ψ hg hψ
    exact hmoff ψ hg.1 hg.2 hψ
  -- the new outcome
  refine ⟨(τ A) • Measure.dirac ψ1 + (τ Aᶜ) • Measure.dirac ψ0, {ψ1}, ⟨⟨IsProbabilityMeasure.mk ?_, fun B hB => ?_⟩,
    measurableSet_singleton _, ?_⟩, ?_, ?_, ?_⟩
  · simp [Measure.add_apply, measure_add_measure_compl hA]
  · rw [two_int (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      npool_real τ ψs hτA B]
    have h2 : τ.real Aᶜ * (ψ0 : Measure ℝ).real B = (pool τ Aᶜ).real B := by
      by_cases h : τ Aᶜ = 0
      · have hp : pool τ Aᶜ = 0 := by
          rw [← Measure.measure_univ_eq_zero, pool_univ]; exact h
        rw [hp, measureReal_def, h]; simp
      · exact npool_real τ ψ1 h B
    rw [h2, ← pool_eq_G hτ, ← pool_add τ hA, measureReal_def, measureReal_def, measureReal_def,
      Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  · intro ψ hψ ψt _
    have hψ' := two_supp _ _ ψ1 ψ0 hψ
    have hind : ({ψ1} : Set Posterior).indicator (acceptProb E) ψt ≤ acceptProb E ψ1 := by
      by_cases ht : ψt = ψ1
      · rw [ht, indicator_of_mem (mem_singleton _)]
      · rw [indicator_of_notMem (show ψt ∉ ({ψ1} : Set Posterior) from ht)]; exact q_nonneg E _
    have hind0 : 0 ≤ ({ψ1} : Set Posterior).indicator (acceptProb E) ψt :=
      indicator_nonneg (fun _ _ => q_nonneg E _) _
    by_cases h1 : ψ = ψ1
    · rw [h1]
      simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ1)]
      exact max_le (mul_nonneg hm1pos.le (q_nonneg E _))
        (mul_le_mul_of_nonneg_left hind hm1pos.le)
    · have h0 : ψ = ψ0 := by
        rcases hψ' with h | h
        · exact absurd h h1
        · exact h
      have hc : τ Aᶜ ≠ 0 := by
        intro hc; apply h1; rw [h0, hψ0_def, npool_default τ ψ1 hc]
      simp only [deviation, onPath, indicator_of_notMem (show ψ ∉ ({ψ1} : Set Posterior) from h1)]
      rw [h0]
      exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg (hm0 hc) hind0)
  · unfold IsBinary
    calc (realizable _).encard ≤ ({ψ1, ψ0} : Set Posterior).encard :=
          Set.encard_le_encard (two_supp _ _ _ _)
      _ ≤ ({ψ0} : Set Posterior).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; rfl
  · calc (({ψ1} : Set Posterior) ∩ _).encard ≤ ({ψ1} : Set Posterior).encard :=
          Set.encard_le_encard inter_subset_left
      _ = 1 := Set.encard_singleton _
  · rw [hval]
    unfold Env.value valueWith
    rw [two_int (measure_ne_top _ _) (measure_ne_top _ _)]
    have hp1 : onPath (meanPayoff E.u) (acceptProb E) {ψ1} ψ1 =
        meanPayoff E.u ψ1 * acceptProb E ψ1 := by
      simp [onPath]
    have hp0 : 0 ≤ onPath (meanPayoff E.u) (acceptProb E) {ψ1} ψ0 := by
      by_cases h : ψ0 = ψ1
      · rw [h, hp1]; exact mul_nonneg hm1pos.le (q_nonneg E _)
      · simp [onPath, h]
    rw [hp1, ← measureReal_def, ← measureReal_def]
    have e1 : τ.real A * meanPayoff E.u ψ1 = ∫ ψ in A, mt ψ ∂τ := by
      rw [hmψ1]; field_simp
    have k1 : τ.real A * (meanPayoff E.u ψ1 * acceptProb E ψ1) =
        (∫ ψ in A, mt ψ ∂τ) * acceptProb E ψ1 := by rw [← e1]; ring
    have k2 := mul_le_mul_of_nonneg_left hq1 hIA.le
    have k3 := mul_nonneg (measureReal_nonneg (μ := τ) (s := Aᶜ)) hp0
    rw [k1]; nlinarith

end T1
end UnanimousConsent

namespace UnanimousConsent
namespace P2
open PostLib T1

section gen
variable {m q : Posterior → ℝ} {τ : Measure Posterior} {P : Set Posterior}
  (htr : IsTrustworthyWith m q τ P)
include htr

lemma gtr2 {ψ : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∈ P) : 0 ≤ m ψ * q ψ := by
  have := htr ψ hR ψ hR
  simp only [deviation, onPath, indicator_of_mem hP] at this
  exact (le_max_left _ _).trans this

lemma gtr3 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∈ P) (hm : 0 < m ψ)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : q ψt ≤ q ψ := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_mem hP, indicator_of_mem hPt] at this
  exact le_of_mul_le_mul_left ((le_max_right _ _).trans this) hm

lemma gtr4 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∉ P)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : m ψ * q ψt ≤ 0 := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_notMem hP, indicator_of_mem hPt] at this
  exact (le_max_right _ _).trans this

lemma goff {ψ : Posterior} (hR : ψ ∈ realizable τ) (hq : 0 ≤ q ψ) (hm : ψ ∈ P → m ψ ≤ 0) :
    onPath m q P ψ = 0 := by
  by_cases hP : ψ ∈ P
  · have h1 := gtr2 htr hR hP
    have h2 := hm hP
    simp only [onPath, indicator_of_mem hP]
    nlinarith
  · simp [onPath, indicator_of_notMem hP]

end gen

lemma id_bdd (x : ℝ) : |stateSpace.indicator (fun θ : ℝ => θ) x| ≤ 1 :=
  ind_bdd zero_le_one (fun θ hθ => abs_le.mpr hθ) x

lemma mean_eq (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) :
    postMean ψ = ∫ x, stateSpace.indicator (fun θ : ℝ => θ) x ∂(ψ : Measure ℝ) :=
  int_ind ψ hψ _

lemma mean_mem (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) :
    postMean ψ ∈ stateSpace := by
  rw [mean_eq ψ hψ]
  exact abs_le.mp (int_abs_le ψ id_bdd)

variable (R : RichEnv) (hR : R.Standing)
include hR

lemma q_nonneg (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) :
    0 ≤ R.expAction ψ := by
  unfold RichEnv.expAction
  apply integral_nonneg_of_ae
  have : ∀ᵐ l ∂(R.F), l ∈ R.Λ := by rw [ae_iff]; exact hR.F_supp
  filter_upwards [this] with l hl
  exact hR.A_nonneg (hR.astar_mem _ (mean_mem ψ hψ) l hl)

lemma q_mono {ψ ψ' : Posterior} (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0)
    (hψ' : (ψ' : Measure ℝ) stateSpaceᶜ = 0) (h : postMean ψ ≤ postMean ψ') :
    R.expAction ψ ≤ R.expAction ψ' := by
  unfold RichEnv.expAction
  apply integral_mono_ae (hR.astar_integrable _ (mean_mem ψ hψ))
    (hR.astar_integrable _ (mean_mem ψ' hψ'))
  have : ∀ᵐ l ∂(R.F), l ∈ R.Λ := by rw [ae_iff]; exact hR.F_supp
  filter_upwards [this] with l hl
  exact hR.astar_mono l hl (mean_mem ψ hψ) (mean_mem ψ' hψ') h

lemma trivial_outcome :
    ∃ τ' P', IsTest R.G τ' ∧ MeasurableSet P' ∧ R.IsTrustworthy τ' P' ∧ IsBinary τ' ∧
      (P' ∩ realizable τ').encard ≤ 1 ∧ R.value τ' P' = 0 := by
  have := hR.G_prob
  let ψG : Posterior := ⟨R.G, hR.G_prob⟩
  refine ⟨Measure.dirac ψG, ∅, ⟨inferInstance, fun B _ => ?_⟩, MeasurableSet.empty, ?_, ?_, ?_, ?_⟩
  · rw [integral_dirac]; rfl
  · intro ψ _ ψt _
    simp [deviation, onPath]
  · have h := two_supp 1 0 ψG ψG
    simp only [one_smul, zero_smul, add_zero, insert_eq_of_mem, mem_singleton_iff] at h
    unfold IsBinary
    calc (realizable (Measure.dirac ψG)).encard ≤ ({ψG} : Set Posterior).encard :=
          Set.encard_le_encard h
      _ = 1 := Set.encard_singleton _
      _ ≤ 2 := by norm_num
  · simp
  · simp [RichEnv.value, valueWith, onPath]

theorem p2_core (τ : Measure Posterior) (P : Set Posterior) (hτ : IsTest R.G τ)
    (hP : MeasurableSet P) (htr : R.IsTrustworthy τ P) :
    ∃ τ' P', IsTest R.G τ' ∧ MeasurableSet P' ∧ R.IsTrustworthy τ' P' ∧ IsBinary τ' ∧
      (P' ∩ realizable τ').encard ≤ 1 ∧ R.value τ P ≤ R.value τ' P' := by
  have := hτ.1
  have := hR.G_prob
  have := hR.F_prob
  obtain ⟨Cu0, hCu⟩ := hR.u_bdd
  set Cu := max Cu0 0
  have hCu0 : 0 ≤ Cu := le_max_right _ _
  have hCu' : ∀ θ ∈ stateSpace, |R.u θ| ≤ Cu := fun θ hθ => (hCu θ hθ).trans (le_max_left _ _)
  have hut : Measurable (stateSpace.indicator R.u) := hR.u_meas.indicator measurableSet_Icc
  have hutb : ∀ x, |stateSpace.indicator R.u x| ≤ Cu := ind_bdd hCu0 hCu'
  set mt : Posterior → ℝ := fun ψ => ∫ x, stateSpace.indicator R.u x ∂(ψ : Measure ℝ) with hmt_def
  have hmt : Measurable mt := meas_int hut hutb
  have hmti : Integrable mt τ := Integrable.of_bound hmt.aestronglyMeasurable Cu
    (ae_of_all _ fun ψ => by rw [Real.norm_eq_abs]; exact int_abs_le ψ hutb)
  have hΘc : MeasurableSet (stateSpaceᶜ : Set ℝ) := measurableSet_Icc.compl
  set A : Set Posterior := P ∩ {ψ | 0 < mt ψ} ∩ {ψ : Posterior | (ψ : Measure ℝ) stateSpaceᶜ = 0}
    with hA_def
  have hA : MeasurableSet A := (hP.inter (measurableSet_lt measurable_const hmt)).inter
    (meas_eval hΘc (measurableSet_singleton 0))
  have hm_eq : ∀ ψ : Posterior, (ψ : Measure ℝ) stateSpaceᶜ = 0 → meanPayoff R.u ψ = mt ψ :=
    fun ψ hψ => int_ind ψ hψ R.u
  have hgood : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ ∧ (ψ : Measure ℝ) stateSpaceᶜ = 0 :=
    (realizable_ae τ).and (ae_post_Θ hτ hR.G_supp)
  have hoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A →
      onPath (meanPayoff R.u) R.expAction P ψ = 0 := by
    intro ψ hRψ hΘ hnA
    apply goff htr hRψ (q_nonneg R hR ψ hΘ)
    intro hPψ; rw [hm_eq ψ hΘ]; by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
  obtain ⟨τ0, P0, h0t, h0P, h0tr, h0b, h0e, h0v⟩ := trivial_outcome R hR
  by_cases hmain : ∃ ψs ∈ A, ψs ∈ realizable τ ∧ 0 < R.expAction ψs ∧ τ A ≠ 0
  swap
  · refine ⟨τ0, P0, h0t, h0P, h0tr, h0b, h0e, ?_⟩
    rw [h0v]
    have : R.value τ P = 0 := by
      unfold RichEnv.value valueWith
      by_cases hτA : τ A = 0
      · apply integral_eq_zero_of_ae
        have hAc : ∀ᵐ ψ ∂τ, ψ ∉ A := measure_eq_zero_iff_ae_notMem.mp hτA
        filter_upwards [hgood, hAc] with ψ hg hnA
        exact hoff ψ hg.1 hg.2 hnA
      · apply integral_eq_zero_of_ae
        filter_upwards [hgood] with ψ hg
        by_cases hψA : ψ ∈ A
        · have hq0 : R.expAction ψ = 0 := by
            by_contra hq
            exact hmain ⟨ψ, hψA, hg.1, lt_of_le_of_ne (q_nonneg R hR ψ hg.2) (Ne.symm hq), hτA⟩
          simp [onPath, indicator_of_mem hψA.1.1, hq0]
        · exact hoff ψ hg.1 hg.2 hψA
    rw [this]
  obtain ⟨ψs, hψsA, hψsR, hqs, hτA⟩ := hmain
  have hqc : ∀ ψ ∈ A, ψ ∈ realizable τ → R.expAction ψ = R.expAction ψs := by
    intro ψ hψA hψR
    have m1 : 0 < meanPayoff R.u ψ := by rw [hm_eq ψ hψA.2]; exact hψA.1.2
    have m2 : 0 < meanPayoff R.u ψs := by rw [hm_eq ψs hψsA.2]; exact hψsA.1.2
    exact le_antisymm (gtr3 htr hψsR hψsA.1.1 m2 hψR hψA.1.1)
      (gtr3 htr hψR hψA.1.1 m1 hψsR hψsA.1.1)
  have hmoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A → mt ψ ≤ 0 := by
    intro ψ hRψ hΘ hnA
    by_cases hPψ : ψ ∈ P
    · by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
    · have := gtr4 htr hRψ hPψ hψsR hψsA.1.1
      rw [hm_eq ψ hΘ] at this
      by_contra hc; push Not at hc; nlinarith
  have hval : R.value τ P = R.expAction ψs * ∫ ψ in A, mt ψ ∂τ := by
    unfold RichEnv.value valueWith
    rw [← integral_const_mul, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hgood] with ψ hg
    by_cases hψA : ψ ∈ A
    · rw [indicator_of_mem hψA]
      simp only [onPath, indicator_of_mem hψA.1.1]
      rw [hqc ψ hψA hg.1, hm_eq ψ hg.2]; ring
    · rw [indicator_of_notMem hψA]; exact hoff ψ hg.1 hg.2 hψA
  set ψ1 := npool τ A ψs with hψ1_def
  set ψ0 := npool τ Aᶜ ψ1 with hψ0_def
  have hψ1Θ : (ψ1 : Measure ℝ) stateSpaceᶜ = 0 := npool_null τ hτ _ hτA hR.G_supp
  have hτAr : 0 < τ.real A := ENNReal.toReal_pos hτA (measure_ne_top _ _)
  have hmψ1 : meanPayoff R.u ψ1 = (τ.real A)⁻¹ * ∫ ψ in A, mt ψ ∂τ := by
    rw [hm_eq ψ1 hψ1Θ]; exact npool_int τ ψs hτA hut hutb
  have hIA : 0 < ∫ ψ in A, mt ψ ∂τ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hmti.integrableOn]
    · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hτA)
        (measure_mono fun ψ hψ => ⟨hψ.1.2.ne', hψ⟩)
    · filter_upwards [ae_restrict_mem hA] with ψ hψ using hψ.1.2.le
  have hm1pos : 0 < meanPayoff R.u ψ1 := by rw [hmψ1]; positivity
  -- the expected action at the pooled posterior
  set mu : Posterior → ℝ := fun ψ => ∫ x, stateSpace.indicator (fun θ : ℝ => θ) x ∂(ψ : Measure ℝ)
    with hmu_def
  have hmu : Measurable mu := meas_int (measurable_id.indicator measurableSet_Icc) id_bdd
  have hmui : Integrable mu τ := Integrable.of_bound hmu.aestronglyMeasurable 1
    (ae_of_all _ fun ψ => by rw [Real.norm_eq_abs]; exact int_abs_le ψ id_bdd)
  have hmean1 : postMean ψ1 = ⨍ ψ in A, mu ψ ∂τ := by
    rw [mean_eq ψ1 hψ1Θ, setAverage_eq, smul_eq_mul]
    exact npool_int τ ψs hτA (measurable_id.indicator measurableSet_Icc) id_bdd
  have hpos := measure_le_setAverage_pos hτA (measure_ne_top _ _) hmui.integrableOn
  obtain ⟨ψ, hψS, hψg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae hgood)
  have hq1 : R.expAction ψs ≤ R.expAction ψ1 := by
    rw [← hqc ψ hψS.1 hψg.1]
    apply q_mono R hR hψg.2 hψ1Θ
    rw [hmean1, mean_eq ψ hψg.2]; exact hψS.2
  have hm0 : τ Aᶜ ≠ 0 → meanPayoff R.u ψ0 ≤ 0 := by
    intro h
    have hψ0Θ : (ψ0 : Measure ℝ) stateSpaceᶜ = 0 := npool_null τ hτ ψ1 h hR.G_supp
    rw [hm_eq ψ0 hψ0Θ, hmt_def]
    simp only
    rw [npool_int τ ψ1 h hut hutb]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg)
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA.compl] with ψ hg hψ
    exact hmoff ψ hg.1 hg.2 hψ
  have hψ0Θ' : (ψ0 : Measure ℝ) stateSpaceᶜ = 0 := by
    by_cases h : τ Aᶜ = 0
    · rw [hψ0_def, npool_default τ ψ1 h]; exact hψ1Θ
    · exact npool_null τ hτ ψ1 h hR.G_supp
  -- the new outcome
  refine ⟨(τ A) • Measure.dirac ψ1 + (τ Aᶜ) • Measure.dirac ψ0, {ψ1},
    ⟨IsProbabilityMeasure.mk ?_, fun B hB => ?_⟩, measurableSet_singleton _, ?_, ?_, ?_, ?_⟩
  · simp [Measure.add_apply, measure_add_measure_compl hA]
  · rw [two_int (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      npool_real τ ψs hτA B]
    have h2 : τ.real Aᶜ * (ψ0 : Measure ℝ).real B = (pool τ Aᶜ).real B := by
      by_cases h : τ Aᶜ = 0
      · have hp : pool τ Aᶜ = 0 := by
          rw [← Measure.measure_univ_eq_zero, pool_univ]; exact h
        rw [hp, measureReal_def, h]; simp
      · exact npool_real τ ψ1 h B
    rw [h2, ← pool_eq_G hτ, ← pool_add τ hA, measureReal_def, measureReal_def, measureReal_def,
      Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  · intro ψ' hψ' ψt hψt
    have hψ'' := two_supp _ _ ψ1 ψ0 hψ'
    have hψt' := two_supp _ _ ψ1 ψ0 hψt
    have hqt : 0 ≤ R.expAction ψt := by
      rcases hψt' with h | h
      · rw [h]; exact q_nonneg R hR _ hψ1Θ
      · rw [mem_singleton_iff.mp h]; exact q_nonneg R hR _ hψ0Θ'
    have hind : ({ψ1} : Set Posterior).indicator R.expAction ψt ≤ R.expAction ψ1 := by
      by_cases ht : ψt = ψ1
      · rw [ht, indicator_of_mem (mem_singleton _)]
      · rw [indicator_of_notMem (show ψt ∉ ({ψ1} : Set Posterior) from ht)]
        exact q_nonneg R hR _ hψ1Θ
    have hind0 : 0 ≤ ({ψ1} : Set Posterior).indicator R.expAction ψt := by
      by_cases ht : ψt = ψ1
      · rw [ht, indicator_of_mem (mem_singleton _)]; exact q_nonneg R hR _ hψ1Θ
      · rw [indicator_of_notMem (show ψt ∉ ({ψ1} : Set Posterior) from ht)]
    by_cases h1 : ψ' = ψ1
    · rw [h1]
      simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ1)]
      exact max_le (mul_nonneg hm1pos.le (q_nonneg R hR _ hψ1Θ))
        (mul_le_mul_of_nonneg_left hind hm1pos.le)
    · have h0 : ψ' = ψ0 := by
        rcases hψ'' with h | h
        · exact absurd h h1
        · exact h
      have hc : τ Aᶜ ≠ 0 := by
        intro hc; apply h1; rw [h0, hψ0_def, npool_default τ ψ1 hc]
      simp only [deviation, onPath, indicator_of_notMem (show ψ' ∉ ({ψ1} : Set Posterior) from h1)]
      rw [h0]
      exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg (hm0 hc) hind0)
  · unfold IsBinary
    calc (realizable _).encard ≤ ({ψ1, ψ0} : Set Posterior).encard :=
          Set.encard_le_encard (two_supp _ _ _ _)
      _ ≤ ({ψ0} : Set Posterior).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; rfl
  · calc (({ψ1} : Set Posterior) ∩ _).encard ≤ ({ψ1} : Set Posterior).encard :=
          Set.encard_le_encard inter_subset_left
      _ = 1 := Set.encard_singleton _
  · rw [hval]
    unfold RichEnv.value valueWith
    rw [two_int (measure_ne_top _ _) (measure_ne_top _ _)]
    have hp1 : onPath (meanPayoff R.u) R.expAction {ψ1} ψ1 =
        meanPayoff R.u ψ1 * R.expAction ψ1 := by
      simp [onPath]
    have hp0 : 0 ≤ onPath (meanPayoff R.u) R.expAction {ψ1} ψ0 := by
      by_cases h : ψ0 = ψ1
      · rw [h, hp1]; exact mul_nonneg hm1pos.le (q_nonneg R hR _ hψ1Θ)
      · simp [onPath, h]
    rw [hp1, ← measureReal_def, ← measureReal_def]
    have e1 : τ.real A * meanPayoff R.u ψ1 = ∫ ψ in A, mt ψ ∂τ := by
      rw [hmψ1]; field_simp
    have k1 : τ.real A * (meanPayoff R.u ψ1 * R.expAction ψ1) =
        (∫ ψ in A, mt ψ ∂τ) * R.expAction ψ1 := by rw [← e1]; ring
    have k2 := mul_le_mul_of_nonneg_left hq1 hIA.le
    have k3 := mul_nonneg (measureReal_nonneg (μ := τ) (s := Aᶜ)) hp0
    rw [k1]; nlinarith

end P2
end UnanimousConsent

open UnanimousConsent

theorem solution (R : RichEnv) (hR : R.Standing) (τ : Measure Posterior)
    (P : Set Posterior) (hτ : IsTest R.G τ) (hP : MeasurableSet P) (htr : R.IsTrustworthy τ P) :
    ∃ τ' P', IsTest R.G τ' ∧ MeasurableSet P' ∧ R.IsTrustworthy τ' P' ∧ IsBinary τ' ∧
      (P' ∩ realizable τ').encard ≤ 1 ∧ R.value τ P ≤ R.value τ' P' :=
  P2.p2_core R hR τ P hτ hP htr
