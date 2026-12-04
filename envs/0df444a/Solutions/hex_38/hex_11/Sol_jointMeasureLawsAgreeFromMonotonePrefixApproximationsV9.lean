-- Prove2me | solution 1 for jointMeasureLawsAgreeFromMonotonePrefixApproximationsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:44:09.582289+00:00
-- url     : https://prove2.me/submissions/38178e43-6f4b-44ad-8150-09282536e622

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem finiteMeasureLawsDeterminedByFiniteEvaluationBoundsV9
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
open MeasureTheory Set Filter Function
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' Z E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Z] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → Z) (Y : Ω' → Z) (hX : Measurable X) (hY : Measurable Y)
    (N : Ω → Measure E) (M : Ω' → Measure E) (hN : Measurable N) (hM : Measurable M)
    (Nn : Nat → Ω → Measure E) (Mn : Nat → Ω' → Measure E)
    (hNn : ∀ n, Measurable (Nn n)) (hMn : ∀ n, Measurable (Mn n))
    (hL : ∀ n, Measure.map (fun w => (X w,Nn n w)) P =
      Measure.map (fun w => (Y w,Mn n w)) Q)
    (hMonoN : ∀ w A, MeasurableSet A → Monotone (fun n => Nn n w A))
    (hMonoM : ∀ w A, MeasurableSet A → Monotone (fun n => Mn n w A))
    (hSupN : ∀ᵐ w ∂P, ∀ A, MeasurableSet A → N w A = ⨆ n, Nn n w A)
    (hSupM : ∀ᵐ w ∂Q, ∀ A, MeasurableSet A → M w A = ⨆ n, Mn n w A) :
    Measure.map (fun w => (X w,N w)) P = Measure.map (fun w => (Y w,M w)) Q := by
  classical
  let I := {A : Set E // MeasurableSet A} × ENNReal
  let V (F : Finset I) : Set (Measure E) := {μ | ∀ i ∈ F, μ i.1.val ≤ i.2}
  have hV (F : Finset I) : MeasurableSet (V F) := by
    have he : V F = ⋂ i : F, {μ : Measure E | μ i.val.1.val ≤ i.val.2} := by
      ext μ
      simp only [V,Set.mem_ofPred_eq,Set.mem_iInter,Subtype.forall]
    rw [he]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_le (Measure.measurable_coe i.val.1.property) measurable_const)
  have step {W : Type} [MeasurableSpace W] (μ : Measure W) [IsFiniteMeasure μ]
      (U : Set W) (hU : MeasurableSet U) (K : W → Measure E) (Kn : Nat → W → Measure E)
      (hKn : ∀ n, Measurable (Kn n))
      (hMon : ∀ w A, MeasurableSet A → Monotone (fun n => Kn n w A))
      (hSup : ∀ᵐ w ∂μ, ∀ A, MeasurableSet A → K w A = ⨆ n, Kn n w A) (F : Finset I) :
      μ (K ⁻¹' V F ∩ U) = ⨅ n, μ (Kn n ⁻¹' V F ∩ U) := by
    let D (n : Nat) := Kn n ⁻¹' V F ∩ U
    have hD (n : Nat) : MeasurableSet (D n) := ((hKn n) (hV F)).inter hU
    have ha : Antitone D := by
      intro n k hnk w hw
      refine ⟨?_,hw.2⟩
      intro i hi
      exact (hMon w i.1.val i.1.property hnk).trans (hw.1 i hi)
    rw [← ha.measure_iInter (fun n => (hD n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    apply measure_congr
    filter_upwards [hSup] with w hs
    apply propext
    change ((∀ i ∈ F, K w i.1.val ≤ i.2) ∧ w ∈ U) ↔ w ∈ ⋂ n, D n
    simp only [Set.mem_iInter]
    constructor
    · rintro ⟨hF,hU⟩ n
      refine ⟨?_,hU⟩
      intro i hi
      exact (le_iSup (fun k => Kn k w i.1.val) n).trans
        ((hs i.1.val i.1.property).symm.trans_le (hF i hi))
    · intro h
      refine ⟨?_,(h 0).2⟩
      intro i hi
      rw [hs i.1.val i.1.property]
      exact iSup_le (fun n => (h n).1 i hi)
  apply Measure.ext_prod
  intro A B hA hB
  have hp : Measurable (fun w => (X w,N w)) := hX.prodMk hN
  have hq : Measurable (fun w => (Y w,M w)) := hY.prodMk hM
  rw [Measure.map_apply hp (hA.prod hB),Measure.map_apply hq (hA.prod hB)]
  let U := X ⁻¹' A
  let W := Y ⁻¹' A
  have he : Measure.map N (P.restrict U) = Measure.map M (Q.restrict W) := by
    apply finiteMeasureLawsDeterminedByFiniteEvaluationBoundsV9
    intro F
    change (Measure.map N (P.restrict U)) (V F) = (Measure.map M (Q.restrict W)) (V F)
    rw [Measure.map_apply hN (hV F),Measure.map_apply hM (hV F),
      Measure.restrict_apply (hN (hV F)),Measure.restrict_apply (hM (hV F)),
      step P U (hX hA) N Nn hNn hMonoN hSupN F,
      step Q W (hY hA) M Mn hMn hMonoM hSupM F]
    congr 1
    funext n
    have hlo := congrArg (fun μ : Measure (Z × Measure E) => μ (A ×ˢ V F)) (hL n)
    change (Measure.map _ P) (A ×ˢ V F) = (Measure.map _ Q) (A ×ˢ V F) at hlo
    rw [Measure.map_apply (hX.prodMk (hNn n)) (hA.prod (hV F)),
      Measure.map_apply (hY.prodMk (hMn n)) (hA.prod (hV F))] at hlo
    rw [Set.inter_comm (Nn n ⁻¹' V F),Set.inter_comm (Mn n ⁻¹' V F)]
    exact hlo
  have h := congrArg (fun μ : Measure (Measure E) => μ B) he
  change (Measure.map N (P.restrict U)) B = (Measure.map M (Q.restrict W)) B at h
  rw [Measure.map_apply hN hB,Measure.map_apply hM hB,
    Measure.restrict_apply (hN hB),Measure.restrict_apply (hM hB),
    Set.inter_comm (N ⁻¹' B),Set.inter_comm (M ⁻¹' B)] at h
  exact h
