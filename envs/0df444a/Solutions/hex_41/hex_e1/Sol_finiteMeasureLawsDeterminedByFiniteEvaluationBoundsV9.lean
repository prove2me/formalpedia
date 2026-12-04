-- Prove2me | solution 1 for finiteMeasureLawsDeterminedByFiniteEvaluationBoundsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:44:09.42002+00:00
-- url     : https://prove2.me/submissions/937bc49b-d1c7-400c-a4fa-7d109adca010

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (P Q : Measure (Measure E)) [IsFiniteMeasure P]
    (hEq : ∀ F : Finset ({s : Set E // MeasurableSet s} × ENNReal),
      P {μ | ∀ i ∈ F, μ i.1.val ≤ i.2} =
      Q {μ | ∀ i ∈ F, μ i.1.val ≤ i.2}) : P = Q := by
  classical
  let I := {s : Set E // MeasurableSet s} × ENNReal
  let V (F : Finset I) : Set (Measure E) := {μ | ∀ i ∈ F, μ i.1.val ≤ i.2}
  let C : Set (Set (Measure E)) := Set.range V
  have hCm (F : Finset I) : MeasurableSet (V F) := by
    have hV : V F = ⋂ i : F, {μ : Measure E | μ i.val.1.val ≤ i.val.2} := by
      ext μ
      simp only [V,Set.mem_ofPred_eq,Set.mem_iInter,Subtype.forall]
    rw [hV]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_le (Measure.measurable_coe i.val.1.property) measurable_const)
  have hpi : IsPiSystem C := by
    rintro _ ⟨F,rfl⟩ _ ⟨G,rfl⟩ _
    refine ⟨F ∪ G,?_⟩
    ext μ
    simp only [V,Set.mem_ofPred_eq,Set.mem_inter_iff,Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨h,h'⟩ i (hi|hi)
      · exact h i hi
      · exact h' i hi
  have hgen : (inferInstance : MeasurableSpace (Measure E)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change (⨆ s : Set E, ⨆ (_ : MeasurableSet s), MeasurableSpace.comap
        (fun μ : Measure E => μ s) (borel ENNReal)) ≤ _
      apply iSup_le
      intro s
      apply iSup_le
      intro hs
      rw [borel_eq_generateFrom_Iic,MeasurableSpace.comap_generateFrom]
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
      refine ⟨{(⟨s,hs⟩,b)},?_⟩
      ext μ
      simp [V]
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨F,rfl⟩
      exact hCm F
  have hU : V ∅ = Set.univ := by ext μ; simp [V]
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ : Nat => (Set.univ : Set (Measure E))) hgen hpi
    (show (⋃ _ : Nat, (Set.univ : Set (Measure E))) = Set.univ from Set.iUnion_const Set.univ) (fun _ => ⟨∅,hU⟩) (fun _ => measure_ne_top _ _) (by rintro _ ⟨F,rfl⟩; exact hEq F)
