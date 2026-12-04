-- Prove2me | solution 1 for finiteOccupancyLawDeterminedByJointVoidsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:33:08.047858+00:00
-- url     : https://prove2.me/submissions/d37e2bfc-7f2a-4aff-b68e-4d0b7f73e985

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' I : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite I]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → I → Bool) (g : Ω' → I → Bool)
    (hf : Measurable f) (hg : Measurable g)
    (hVoid : ∀ S : Finset I,
      P {w | ∀ i ∈ S, f w i = false} = Q {w | ∀ i ∈ S, g w i = false}) :
    Measure.map f P = Measure.map g Q := by
  classical
  letI := Fintype.ofFinite I
  let e (S T : Finset I) : Set Ω :=
    {w | (∀ i ∈ S, f w i = false) ∧ (∀ i ∈ T, f w i = true)}
  let e' (S T : Finset I) : Set Ω' :=
    {w | (∀ i ∈ S, g w i = false) ∧ (∀ i ∈ T, g w i = true)}
  have hm {W : Type} [MeasurableSpace W] (k : W → I → Bool) (hk : Measurable k)
      (S T : Finset I) : MeasurableSet
        {w | (∀ i ∈ S, k w i = false) ∧ (∀ i ∈ T, k w i = true)} := by
    have h (U : Finset I) (b : Bool) : MeasurableSet {w | ∀ i ∈ U, k w i = b} := by
      have he : {w | ∀ i ∈ U, k w i = b} = ⋂ i : U, {w | k w i.val = b} := by
        ext w
        simp only [Set.mem_ofPred_eq,Set.mem_iInter,Subtype.forall]
      rw [he]
      exact MeasurableSet.iInter (fun i => measurableSet_eq_fun
        ((measurable_pi_apply i.val).comp hk) measurable_const)
    exact (h S false).inter (h T true)
  have he (S T : Finset I) : P (e S T) = Q (e' S T) := by
    induction T using Finset.induction_on generalizing S with
    | empty => simpa only [e,e',Finset.notMem_empty,false_implies,implies_true,and_true] using hVoid S
    | insert i T hi ih =>
      have split {W : Type} (k : W → I → Bool) :
          {w | (∀ j ∈ S, k w j = false) ∧ (∀ j ∈ insert i T, k w j = true)} =
          {w | (∀ j ∈ S, k w j = false) ∧ (∀ j ∈ T, k w j = true)} \
          {w | (∀ j ∈ insert i S, k w j = false) ∧ (∀ j ∈ T, k w j = true)} := by
        ext w
        simp only [Set.mem_ofPred_eq,Set.mem_sdiff,Finset.forall_mem_insert]
        cases k w i <;> simp <;> tauto
      have hsub : e (insert i S) T ⊆ e S T :=
        fun _ w => ⟨fun j hj => w.1 j (Finset.mem_insert_of_mem hj),w.2⟩
      have hsub' : e' (insert i S) T ⊆ e' S T :=
        fun _ w => ⟨fun j hj => w.1 j (Finset.mem_insert_of_mem hj),w.2⟩
      rw [show e S (insert i T) = e S T \ e (insert i S) T from split f,
        show e' S (insert i T) = e' S T \ e' (insert i S) T from split g,
        measure_sdiff hsub (hm f hf _ _).nullMeasurableSet (measure_ne_top _ _),
        measure_sdiff hsub' (hm g hg _ _).nullMeasurableSet (measure_ne_top _ _),
        ih,ih]
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply hf (measurableSet_singleton v),Measure.map_apply hg (measurableSet_singleton v)]
  let S := Finset.univ.filter (fun i => v i = false)
  let T := Finset.univ.filter (fun i => v i = true)
  have hform {W : Type} (k : W → I → Bool) :
      k ⁻¹' {v} = {w | (∀ i ∈ S, k w i = false) ∧ (∀ i ∈ T, k w i = true)} := by
    ext w
    change k w = v ↔ (∀ i ∈ S, k w i = false) ∧ (∀ i ∈ T, k w i = true)
    constructor
    · rintro rfl
      exact ⟨fun i hi => (Finset.mem_filter.mp hi).2,fun i hi => (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨hS,hT⟩
      funext i
      cases hv : v i
      · exact hS i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
      · exact hT i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
  rw [hform f,hform g]
  exact he S T
