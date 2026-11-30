-- Prove2me | solution 1 for Kyprianou.Ch05.genericWholePathLawEqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:16:53.919665+00:00
-- url     : https://prove2.me/submissions/60986439-8e9b-4352-94a6-4492bc6f2547

import Mathlib
import Theorems.hex_a0.hex_3c.Thm_Kyprianou_Ch05_genericPiPathMeasureEqV1
open Kyprianou.Ch05
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {E I Omega Lambda : Type} [MeasurableSpace E] [MeasurableSpace Omega]
    [MeasurableSpace Lambda] (P : Measure Omega) (Q : Measure Lambda)
    (Y : Omega → I → E) (Z : Lambda → I → E)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z Q) (hP : P univ ≠ ⊤)
    (hFinite : ∀ J : Finset I,
      P.map (fun w => fun j : J => Y w j.1) = Q.map (fun w => fun j : J => Z w j.1)) :
    P.map Y = Q.map Z := by
  apply genericPiPathMeasureEqV1
  · rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ]
    simpa using hP
  · intro J B hB
    let C : Set (J → E) := Set.pi univ (fun j : J => B j.1)
    have hC : MeasurableSet C := MeasurableSet.univ_pi (fun j => hB j.1 j.2)
    have hM : MeasurableSet (Set.pi (J : Set I) B) := MeasurableSet.pi J.countable_toSet hB
    have hmY : AEMeasurable (fun w => fun j : J => Y w j.1) P :=
      (measurable_pi_iff.mpr (fun j : J => measurable_pi_apply j.1)).comp_aemeasurable hY
    have hmZ : AEMeasurable (fun w => fun j : J => Z w j.1) Q :=
      (measurable_pi_iff.mpr (fun j : J => measurable_pi_apply j.1)).comp_aemeasurable hZ
    rw [Measure.map_apply_of_aemeasurable hY hM, Measure.map_apply_of_aemeasurable hZ hM]
    have h := congrArg (fun m : Measure (J → E) => m C) (hFinite J)
    rw [Measure.map_apply_of_aemeasurable hmY hC,Measure.map_apply_of_aemeasurable hmZ hC] at h
    have heY : (fun w => fun j : J => Y w j.1) ⁻¹' C = Y ⁻¹' Set.pi (J : Set I) B := by
      ext w
      simp [C,Set.mem_pi]
    have heZ : (fun w => fun j : J => Z w j.1) ⁻¹' C = Z ⁻¹' Set.pi (J : Set I) B := by
      ext w
      simp [C,Set.mem_pi]
    rw [heY,heZ] at h
    exact h
