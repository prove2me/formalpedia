-- Prove2me | solution 1 for restrictDiracSetSumEqualsIntersectedPointSetV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:59:11.399946+00:00
-- url     : https://prove2.me/submissions/b68b9825-0f19-4c06-9527-5e8156534996

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (A R : Set E) (hR : MeasurableSet R) :
    (Measure.sum (fun a : A => Measure.dirac a.val)).restrict R =
      Measure.sum (fun a : ↑(A ∩ R) => Measure.dirac a.val) := by
  classical
  ext B hB
  rw [Measure.restrict_apply hB,Measure.sum_apply _ (hB.inter hR),Measure.sum_apply _ hB]
  let U : Set A := {a | a.val ∈ R}
  have he (a : A) : Measure.dirac a.val (B ∩ R) =
      U.indicator (fun a : A => Measure.dirac a.val B) a := by
    simp_rw [Measure.dirac_apply' _ (hB.inter hR),Measure.dirac_apply' _ hB]
    by_cases ha : a.val ∈ R <;> by_cases hb : a.val ∈ B <;> simp [U,ha,hb]
  simp_rw [he]
  rw [← tsum_subtype]
  let e : U ≃ ↑(A ∩ R) :=
    { toFun := fun a => ⟨a.val.val,a.val.property,a.property⟩
      invFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
      left_inv := fun a => rfl
      right_inv := fun a => rfl }
  exact e.tsum_eq (fun a : ↑(A ∩ R) => Measure.dirac a.val B)
