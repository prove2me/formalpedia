-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_finite_rectangle_measure_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:38:09.433396+00:00
-- url     : https://prove2.me/submissions/1c5dab11-a058-4c7d-a658-3984c85f3a67

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Prod
open MeasureTheory MeasurableSpace Set
open scoped ENNReal
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure (ℝ × ℝ)) (s t : ℝ) (B : Set ℝ)
    (hB : MeasurableSet B)
    (hf : ∀ ω, M ω (Ioc s t ×ˢ B) < ⊤)
    (hRect : ∀ u : ℝ, ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun ω => M ω (Ioc s u ×ˢ A))) :
    Measurable (fun ω => (M ω).restrict (Ioc s t ×ˢ B)) := by
  let C : Set (Set ℝ) := range Iic
  let D : Set (Set ℝ) := {A | MeasurableSet A}
  let S : Set (Set (ℝ × ℝ)) := image2 (· ×ˢ ·) C D
  have hspan : IsCountablySpanning C := by
    refine ⟨fun n : ℕ => Iic (n : ℝ), fun n => ⟨(n : ℝ),rfl⟩, ?_⟩
    ext r
    simp only [mem_iUnion,mem_Iic,mem_univ,iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨n,hn.le⟩
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) = generateFrom S :=
    (generateFrom_eq_prod (borel_eq_generateFrom_Iic ℝ).symm
      generateFrom_measurableSet hspan isCountablySpanning_measurableSet).symm
  have hpi : IsPiSystem S := isPiSystem_Iic.prod isPiSystem_measurableSet
  let (ω : Ω) : IsFiniteMeasure ((M ω).restrict (Ioc s t ×ˢ B)) :=
    ⟨by simpa using hf ω⟩
  apply Measurable.measure_of_isPiSystem hgen hpi
  · rintro _ ⟨L,⟨u,rfl⟩,A,hA,rfl⟩
    change MeasurableSet A at hA
    simp only [Measure.restrict_apply (measurableSet_Iic.prod hA),prod_inter_prod]
    have heq : Iic u ∩ Ioc s t = Ioc s (min u t) := by
      ext r
      simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
      tauto
    rw [heq]
    exact hRect (min u t) (A ∩ B) (hA.inter hB)
  · simpa using hRect t B hB
