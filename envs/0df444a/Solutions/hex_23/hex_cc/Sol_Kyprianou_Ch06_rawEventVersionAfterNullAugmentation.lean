-- Prove2me | solution 1 for Kyprianou.Ch06.rawEventVersionAfterNullAugmentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:12:38.083355+00:00
-- url     : https://prove2.me/submissions/7ac25f1f-6cc6-4dbb-9324-3eef78de2e5a

import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- Adding ambient null sets to a sigma algebra does not change its events modulo null sets. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega] (P : Measure Omega)
    (H : MeasurableSpace Omega) (A : Set Omega)
    (hA : @MeasurableSet Omega
      (H ⊔ MeasurableSpace.generateFrom {S : Set Omega | ∃ N : Set Omega,
        @MeasurableSet Omega m N ∧ P N = 0 ∧ S ⊆ N}) A) :
    ∃ B : Set Omega, @MeasurableSet Omega H B ∧ A =ᵐ[P] B := by
  classical
  let K : MeasurableSpace Omega := {
    MeasurableSet' := fun S => ∃ B : Set Omega, @MeasurableSet Omega H B ∧ S =ᵐ[P] B
    measurableSet_empty := ⟨∅,H.measurableSet_empty,EventuallyEq.rfl⟩
    measurableSet_compl := by
      intro S hS
      obtain ⟨B,hB,hEq⟩ := hS
      refine ⟨Bᶜ,H.measurableSet_compl B hB,?_⟩
      filter_upwards [hEq] with w hw
      exact propext (not_congr (Iff.of_eq hw))
    measurableSet_iUnion := by
      intro S hS
      choose B hB hEq using hS
      refine ⟨⋃ n, B n,H.measurableSet_iUnion B hB,?_⟩
      filter_upwards [ae_all_iff.mpr hEq] with w hw
      apply propext
      change (w ∈ ⋃ n, S n) ↔ (w ∈ ⋃ n, B n)
      simp only [mem_iUnion]
      exact exists_congr (fun n => Iff.of_eq (hw n))
  }
  have hHK : H ≤ K := by
    intro S hS
    exact ⟨S,hS,EventuallyEq.rfl⟩
  have hNK : MeasurableSpace.generateFrom {S : Set Omega | ∃ N : Set Omega,
      @MeasurableSet Omega m N ∧ P N = 0 ∧ S ⊆ N} ≤ K := by
    apply MeasurableSpace.generateFrom_le
    rintro S ⟨N,_,hN,hsub⟩
    refine ⟨∅,H.measurableSet_empty,?_⟩
    have hn : ∀ᵐ w ∂P, w ∉ S := by
      apply ae_iff.mpr
      simpa using measure_mono_null hsub hN
    filter_upwards [hn] with w hw
    exact propext (iff_false_intro hw)
  exact (sup_le hHK hNK) A hA
