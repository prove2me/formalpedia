-- Prove2me | solution 1 for DynPrincipalAgent.HJB.bmo_independent_enlargement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:06:39.838171+00:00
-- url     : https://prove2.me/submissions/ca87a0e5-8b5f-4a33-9131-f525f138642a

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42i

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- **Conditional bounds survive an independent enlargement.** Let `𝒢` be independent of `ℋ`, let
`ℱ' ≤ ℋ`, and let `Y ≥ 0` be `ℋ`-measurable with `E[Y; A'] ≤ c P(A')` for every `A' ∈ ℱ'`. Then
`E[Y; A] ≤ c P(A)` for every `A ∈ 𝒢 ∨ ℱ'`. -/
theorem indep_bmo {G F' H : MeasurableSpace Ω} (hG : G ≤ mΩ) (hFH : F' ≤ H) (hH : H ≤ mΩ)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hind : Indep G H P) {Y : Ω → ℝ≥0∞}
    (hY : Measurable[H] Y) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbmo : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) :
    ∀ A, MeasurableSet[G ⊔ F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A := by
  have hF : F' ≤ mΩ := hFH.trans hH
  have hYfin : ∫⁻ ω, Y ω ∂P ≠ ∞ := by
    have := hbmo univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, mul_one] at this
    exact ne_top_of_le_ne_top hc this
  haveI : IsFiniteMeasure (P.withDensity Y) := isFiniteMeasure_withDensity hYfin
  -- the density of `Y P` on `ℱ'`
  set ρ := P.trim hF with hρ
  set ν := (P.withDensity Y).trim hF with hν
  have hνρ : ν ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [hρ, trim_measurableSet_eq hF hs] at hs0
    rw [hν, trim_measurableSet_eq hF hs]
    exact withDensity_absolutelyContinuous P Y hs0
  set Y' := ν.rnDeriv ρ with hY'
  have hY'm : Measurable[F'] Y' := Measure.measurable_rnDeriv ν ρ
  have hY'set : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y' ω ∂P = ∫⁻ ω in A, Y ω ∂P := by
    intro A hA
    rw [← setLIntegral_trim hF hY'm hA, Measure.setLIntegral_rnDeriv hνρ, hν,
      trim_measurableSet_eq hF hA, withDensity_apply _ (hF _ hA)]
  -- `Y' ≤ c` almost surely
  have hY'c : ∀ᵐ ω ∂P, Y' ω ≤ c := by
    have : ∀ᵐ ω ∂ρ, Y' ω ≤ (fun _ => c) ω := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hY'm fun s hs _ => ?_
      rw [setLIntegral_trim hF hY'm hs, hY'set s hs, setLIntegral_const, hρ,
        trim_measurableSet_eq hF hs]
      exact hbmo s hs
    exact ae_of_ae_trim hF this
  -- rectangles `g ∩ a`
  have hrect : ∀ g a, MeasurableSet[G] g → MeasurableSet[F'] a →
      ∫⁻ ω in g ∩ a, Y ω ∂P = ∫⁻ ω in g ∩ a, Y' ω ∂P := by
    intro g a hg ha
    have key : ∀ W : Ω → ℝ≥0∞, Measurable[H] W →
        ∫⁻ ω in g ∩ a, W ω ∂P = P g * ∫⁻ ω in a, W ω ∂P := by
      intro W hW
      rw [← lintegral_indicator ((hG _ hg).inter (hF _ ha)), ← lintegral_indicator (hF _ ha)]
      have : (g ∩ a).indicator W = fun ω => g.indicator (fun _ => (1 : ℝ≥0∞)) ω * a.indicator W ω := by
        funext ω
        by_cases h1 : ω ∈ g <;> by_cases h2 : ω ∈ a <;> simp [h1, h2, indicator]
      have hgm : Measurable[G] (g.indicator (fun _ => (1 : ℝ≥0∞))) :=
        Measurable.indicator measurable_const hg
      have ham : Measurable[H] (a.indicator W) := hW.indicator (hFH _ ha)
      rw [this, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hG hH hind
        hgm ham, lintegral_indicator_const (hG _ hg), one_mul]
    rw [key Y hY, key Y' (hY'm.mono hFH le_rfl), hY'set a ha]
  -- extension to `𝒢 ∨ ℱ'`
  have hGF : G ⊔ F' ≤ mΩ := sup_le hG hF
  set C : Set (Set Ω) := {s | ∃ g a, MeasurableSet[G] g ∧ MeasurableSet[F'] a ∧ s = g ∩ a} with hC
  have hgen : G ⊔ F' = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le (fun g hg => ?_) (fun a ha => ?_)) ?_
    · exact MeasurableSpace.measurableSet_generateFrom ⟨g, univ, hg, MeasurableSet.univ,
        (inter_univ g).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, a, MeasurableSet.univ, ha,
        (univ_inter a).symm⟩
    · refine MeasurableSpace.generateFrom_le fun s hs => ?_
      obtain ⟨g, a, hg, ha, rfl⟩ := hs
      exact MeasurableSet.inter ((le_sup_left : G ≤ G ⊔ F') _ hg) ((le_sup_right : F' ≤ G ⊔ F') _ ha)
  have hpi : IsPiSystem C := by
    rintro s ⟨g1, a1, hg1, ha1, rfl⟩ t ⟨g2, a2, hg2, ha2, rfl⟩ _
    refine ⟨g1 ∩ g2, a1 ∩ a2, hg1.inter hg2, ha1.inter ha2, ?_⟩
    ext ω; simp only [mem_inter_iff]; tauto
  have hY'fin : ∫⁻ ω, Y' ω ∂P ≠ ∞ := by
    have := hY'set univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    rw [this]; exact hYfin
  haveI : IsFiniteMeasure (P.withDensity Y') := isFiniteMeasure_withDensity hY'fin
  have hext : (P.withDensity Y).trim hGF = (P.withDensity Y').trim hGF := by
    refine ext_of_generate_finite C hgen hpi (fun s hs => ?_) ?_
    · obtain ⟨g, a, hg, ha, rfl⟩ := hs
      have hm : MeasurableSet[G ⊔ F'] (g ∩ a) :=
        MeasurableSet.inter ((le_sup_left : G ≤ G ⊔ F') _ hg) ((le_sup_right : F' ≤ G ⊔ F') _ ha)
      rw [trim_measurableSet_eq hGF hm, trim_measurableSet_eq hGF hm,
        withDensity_apply _ (hGF _ hm), withDensity_apply _ (hGF _ hm), hrect g a hg ha]
    · rw [trim_measurableSet_eq hGF MeasurableSet.univ, trim_measurableSet_eq hGF MeasurableSet.univ,
        withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
        ← inter_univ univ, hrect univ univ MeasurableSet.univ MeasurableSet.univ]
  intro A hA
  have h1 : ∫⁻ ω in A, Y ω ∂P = ∫⁻ ω in A, Y' ω ∂P := by
    rw [← withDensity_apply _ (hGF _ hA), ← withDensity_apply _ (hGF _ hA),
      ← trim_measurableSet_eq hGF hA, ← trim_measurableSet_eq hGF hA, hext]
  rw [h1]
  calc ∫⁻ ω in A, Y' ω ∂P ≤ ∫⁻ _ in A, c ∂P := lintegral_mono_ae (ae_restrict_of_ae hY'c)
    _ = c * P A := setLIntegral_const _ _

end Q42i
end DynPrincipalAgent.HJB

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {G F' H : MeasurableSpace Ω} (hG : G ≤ mΩ) (hFH : F' ≤ H) (hH : H ≤ mΩ)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hind : Indep G H P) {Y : Ω → ℝ≥0∞}
    (hY : Measurable[H] Y) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbmo : ∀ A, MeasurableSet[F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A) :
    ∀ A, MeasurableSet[G ⊔ F'] A → ∫⁻ ω in A, Y ω ∂P ≤ c * P A :=
  @DynPrincipalAgent.HJB.Q42i.indep_bmo Ω mΩ G F' H hG hFH hH P _ hind Y hY c hc hbmo
