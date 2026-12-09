-- Prove2me | solution 1 for Noba2021.Bridges.indepAfterAddingNullSets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:41:14.12853+00:00
-- url     : https://prove2.me/submissions/ad4ca6d9-abdd-45b8-9566-34905ede63f6

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (mA mB : MeasurableSpace Ω)
    (hA : mA ≤ mΩ) (hB : mB ≤ mΩ) (h : Indep mA mB P) :
    let N : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.generateFrom {s : Set Ω | P s=0}
    Indep mA (mB ⊔ N ()) P := by
  dsimp only
  let N : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.generateFrom {s : Set Ω | P s=0}
  let C : Unit → MeasurableSpace Ω := fun _ =>
    { MeasurableSet' := fun A => ∃ B, @MeasurableSet Ω mB B ∧ A =ᵐ[P] B
      measurableSet_empty := ⟨∅,@MeasurableSet.empty Ω mB,EventuallyEq.rfl⟩
      measurableSet_compl := by
        intro A h
        obtain ⟨B,hBm,hAB⟩ := h
        exact ⟨Bᶜ,@MeasurableSet.compl Ω B mB hBm,hAB.mono (fun x hx => by
          change (¬ A x)=(¬ B x)
          rw [hx])⟩
      measurableSet_iUnion := by
        intro A h
        choose B hBm hEq using h
        exact ⟨⋃ n,B n, (@MeasurableSet.iUnion Ω ℕ mB inferInstance B hBm),
          Filter.EventuallyEq.countable_iUnion hEq⟩ }
  have hbC : mB ≤ C () := fun s hs => ⟨s,hs,EventuallyEq.rfl⟩
  have hnC : N () ≤ C () := by
    apply MeasurableSpace.generateFrom_le
    intro s hs
    refine ⟨∅,@MeasurableSet.empty Ω mB,?_⟩
    have hh : ∀ᵐ x ∂P, x∉s :=
      ae_iff.mpr (by rw [show {x | ¬x∉s}=s from by ext x; simp]; exact hs)
    filter_upwards [hh] with x hx
    apply propext
    exact ⟨fun h => False.elim (hx h),fun h => False.elim h⟩
  have hC : mB ⊔ N () ≤ C () := sup_le hbC hnC
  refine (@indep_iff_forall_indepSet Ω mA (mB ⊔ N ()) mΩ P).mpr ?_
  intro A B hAm hBm
  have hCb : ∃ B', @MeasurableSet Ω mB B' ∧ B=ᵐ[P] B' := hC B hBm
  obtain ⟨B',hB',hEq⟩ := hCb
  have hBcap : mB ⊔ N () ≤ mΩ := sup_le hB
    (MeasurableSpace.generateFrom_le (fun s hs => measurableSet_of_null hs))
  refine (@indepSet_iff_measure_inter_eq_mul Ω mΩ A B (hA _ hAm) (hBcap _ hBm) P inferInstance).mpr ?_
  have hset : (A∩B : Set Ω) =ᵐ[P] (A∩B' : Set Ω) := hEq.mono (fun x hx => by
    change (A x ∧ B x)=(A x ∧ B' x)
    rw [hx])
  rw [measure_congr hEq,measure_congr hset]
  have H := (@indep_iff_forall_indepSet Ω mA mB mΩ P).mp h A B' hAm hB'
  exact H.measure_inter_eq_mul
