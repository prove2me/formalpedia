-- Prove2me | solution 1 for GraphonCheeger.eq_A_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:03:34.376823+00:00
-- url     : https://prove2.me/submissions/67efa878-1bab-47f0-9aca-cf573eb09708

import Definitions.hex_4f.hex_5c.Def_GraphonCheeger_cutDist
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace GraphonCheeger

/-- (A.4), Appendix A, p.81 (Janson, Lo, McDiarmid, Skeja, Skerman, *Graphon Colourings and Limits of Graph Partitions*,
arXiv:2610.38599 (held version, sha256 3d198813…)): for an integrable `F` on `Ω²`,
`‖F‖_□ = sup_{0 ≤ f, g ≤ 1} |∬ F(x, y) f(x) g(y) dµ(x) dµ(y)|`, the supremum over all measurable
`f, g : Ω → [0, 1]`. -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → Ω → ℝ) (hF : Integrable (fun p : Ω × Ω => F p.1 p.2) (μ.prod μ)) :
    cutNorm μ F = sSup {r : ℝ | ∃ f g : Ω → ℝ, Measurable f ∧ Measurable g ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      r = |∫ p, F p.1 p.2 * f p.1 * g p.2 ∂(μ.prod μ)|}  := by
  classical
  have bdd : BddAbove {r : ℝ | ∃ S T : Set Ω, MeasurableSet S ∧ MeasurableSet T ∧ r = |∫ p in S ×ˢ T, F p.1 p.2 ∂(μ.prod μ)|} := by
    refine ⟨∫ p, ‖F p.1 p.2‖ ∂(μ.prod μ), ?_⟩
    rintro r ⟨S, T, _, _, rfl⟩
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hF.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _)))
  have rect : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T → |∫ p in S ×ˢ T, F p.1 p.2 ∂(μ.prod μ)| ≤ GraphonCheeger.cutNorm μ F :=
    fun S T hS hT => le_csSup bdd ⟨S, T, hS, hT, rfl⟩
  set ν : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1) with hν
  haveI : IsProbabilityMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  have layer : ∀ a : ℝ, a ∈ Set.Icc (0:ℝ) 1 → ∫ s, (if s < a then (1:ℝ) else 0) ∂ν = a := by
    intro a ha
    have e : (fun s : ℝ => if s < a then (1:ℝ) else 0) = (Set.Iio a).indicator (fun _ => (1:ℝ)) := by
      funext s; rw [Set.indicator_apply]; rfl
    rw [e, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one, hν,
      measureReal_restrict_apply measurableSet_Iio]
    have : Set.Iio a ∩ Set.Ioc (0:ℝ) 1 = Set.Ioo 0 a := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans ha.2⟩
    rw [this, Real.volume_real_Ioo_of_le ha.1, sub_zero]
  have key : ∀ f g : Ω → ℝ, Measurable f → Measurable g → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) → (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      |∫ p, F p.1 p.2 * f p.1 * g p.2 ∂(μ.prod μ)| ≤ GraphonCheeger.cutNorm μ F := by
    intro f g fm gm fb gb
    set H : (ℝ × ℝ) → (_ × _) → ℝ := fun st p => F p.1 p.2 * (if st.1 < f p.1 then 1 else 0) * (if st.2 < g p.2 then 1 else 0) with hH
    have ind1 : Measurable (fun z : (ℝ × ℝ) × (Ω × Ω) => if z.1.1 < f z.2.1 then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) (fm.comp (measurable_fst.comp measurable_snd))) measurable_const measurable_const
    have ind2 : Measurable (fun z : (ℝ × ℝ) × (Ω × Ω) => if z.1.2 < g z.2.2 then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst) (gm.comp (measurable_snd.comp measurable_snd))) measurable_const measurable_const
    have base : Integrable (fun z : (ℝ × ℝ) × (Ω × Ω) => F z.2.1 z.2.2) ((ν.prod ν).prod (μ.prod μ)) :=
      Integrable.comp_snd hF (ν.prod ν)
    have Hint : Integrable (Function.uncurry H) ((ν.prod ν).prod (μ.prod μ)) := by
      refine Integrable.mono base ((base.aestronglyMeasurable.mul ind1.aestronglyMeasurable).mul ind2.aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun z => ?_))
      show ‖F z.2.1 z.2.2 * _ * _‖ ≤ ‖F z.2.1 z.2.2‖
      rw [norm_mul, norm_mul]
      have a : ∀ c : Prop, [Decidable c] → ‖(if c then (1:ℝ) else 0)‖ ≤ 1 := by
        intro c _; split_ifs <;> simp
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (a _)).trans (mul_le_of_le_one_right (norm_nonneg _) (a _))
    have inner : ∀ p : _ × _, ∫ st, H st p ∂(ν.prod ν) = F p.1 p.2 * f p.1 * g p.2 := by
      intro p
      have e : (fun st : ℝ × ℝ => H st p) = fun st => F p.1 p.2 * ((if st.1 < f p.1 then (1:ℝ) else 0) * (if st.2 < g p.2 then 1 else 0)) := by
        funext st; simp only [hH]; ring
      rw [e, integral_const_mul, integral_prod_mul (fun s : ℝ => if s < f p.1 then (1:ℝ) else 0) (fun s : ℝ => if s < g p.2 then (1:ℝ) else 0),
        layer _ (fb _), layer _ (gb _)]
      ring
    have outer : ∀ st : ℝ × ℝ, |∫ p, H st p ∂(μ.prod μ)| ≤ GraphonCheeger.cutNorm μ F := by
      intro st
      have e : (fun p => H st p) = ({x | st.1 < f x} ×ˢ {y | st.2 < g y}).indicator (fun p => F p.1 p.2) := by
        funext p
        rw [Set.indicator_apply]
        simp only [hH, Set.mem_prod, Set.mem_setOf_eq]
        by_cases a : st.1 < f p.1 <;> by_cases b : st.2 < g p.2 <;> simp [a, b]
      have S : MeasurableSet {x | st.1 < f x} := measurableSet_lt measurable_const fm
      have T : MeasurableSet {y | st.2 < g y} := measurableSet_lt measurable_const gm
      rw [e, integral_indicator (S.prod T)]
      exact rect _ _ S T
    have swap := integral_integral_swap Hint
    rw [show (∫ p, F p.1 p.2 * f p.1 * g p.2 ∂(μ.prod μ)) = ∫ p, ∫ st, H st p ∂(ν.prod ν) ∂(μ.prod μ) from
      integral_congr_ae (Filter.Eventually.of_forall (fun p => (inner p).symm)), ← swap]
    have h := norm_integral_le_of_norm_le_const (μ := ν.prod ν) (f := fun st => ∫ p, H st p ∂(μ.prod μ))
      (C := GraphonCheeger.cutNorm μ F) (Filter.Eventually.of_forall (fun st => by rw [Real.norm_eq_abs]; exact outer st))
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at h
    exact h
  set B := {r : ℝ | ∃ f g : Ω → ℝ, Measurable f ∧ Measurable g ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      r = |∫ p, F p.1 p.2 * f p.1 * g p.2 ∂(μ.prod μ)|} with hB
  have ubB : ∀ r ∈ B, r ≤ GraphonCheeger.cutNorm μ F := by
    rintro r ⟨f, g, fm, gm, fb, gb, rfl⟩
    exact key f g fm gm fb gb
  have sub : {r : ℝ | ∃ S T : Set Ω, MeasurableSet S ∧ MeasurableSet T ∧ r = |∫ p in S ×ˢ T, F p.1 p.2 ∂(μ.prod μ)|} ⊆ B := by
    rintro r ⟨S, T, hS, hT, rfl⟩
    have ib : ∀ A : Set Ω, ∀ x, A.indicator (fun _ => (1:ℝ)) x ∈ Set.Icc (0:ℝ) 1 := by
      intro A x
      rw [Set.indicator_apply]; split_ifs <;> constructor <;> norm_num
    refine ⟨S.indicator (fun _ => 1), T.indicator (fun _ => 1), measurable_const.indicator hS, measurable_const.indicator hT, ib S, ib T, ?_⟩
    congr 1
    rw [← integral_indicator (hS.prod hT)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    simp only [Set.indicator_apply, Set.mem_prod]
    by_cases a : p.1 ∈ S <;> by_cases b : p.2 ∈ T <;> simp [a, b]
  have ne : {r : ℝ | ∃ S T : Set Ω, MeasurableSet S ∧ MeasurableSet T ∧ r = |∫ p in S ×ˢ T, F p.1 p.2 ∂(μ.prod μ)|}.Nonempty :=
    ⟨_, ∅, ∅, MeasurableSet.empty, MeasurableSet.empty, rfl⟩
  apply le_antisymm
  · exact csSup_le_csSup ⟨_, ubB⟩ ne sub
  · exact csSup_le (ne.mono sub) ubB


end GraphonCheeger

