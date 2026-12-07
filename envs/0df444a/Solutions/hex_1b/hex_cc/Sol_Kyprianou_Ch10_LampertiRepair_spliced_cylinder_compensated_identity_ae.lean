-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.spliced_cylinder_compensated_identity_ae
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:02:51.734218+00:00
-- url     : https://prove2.me/submissions/8c951199-d9d0-48e7-8b74-0f75e892955a

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Theorems.hex_5c.hex_f0.Thm_Kyprianou_Ch10_LampertiRepair_product_compensated_history_identity_from_early_and_late_sections

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ] [Nonempty ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (D A : Set Ω) (C : Set (Ω × ξ)) (hD : MeasurableSet D)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hBeforeCylinder : ∀ᵐ w ∂P, ∀ z : ξ, ((w,z) ∈ C ∧ w ∈ D) ↔ w ∈ A)
    (M N : Ω × ξ → ℝ) (hM : Integrable M (P.prod Q)) (hN : Integrable N (P.prod Q))
    (S R : Ω → ℝ)
    (hMmean : ∀ᵐ w ∂(P.restrict A), (∫ z, M (w,z) ∂Q) = S w)
    (hNmean : ∀ᵐ w ∂(P.restrict A), (∫ z, N (w,z) ∂Q) = R w)
    (hEarly : (∫ w in A, S w ∂P) = ∫ w in A, R w ∂P)
    (hLate : ∀ᵐ w ∂(P.restrict Dᶜ),
      (∫ z in {z | (w,z) ∈ C}, M (w,z) ∂Q) =
        ∫ z in {z | (w,z) ∈ C}, N (w,z) ∂Q) :
    (∫ p in C, M p ∂(P.prod Q)) = ∫ p in C, N p ∂(P.prod Q) := by
  have e (J : Ω × ξ → ℝ) :
      (∫ w in D, ∫ z in {z | (w,z) ∈ C}, J (w,z) ∂Q ∂P) =
        ∫ w in A, ∫ z, J (w,z) ∂Q ∂P := by
    rw [← integral_indicator hD,← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hBeforeCylinder] with w H
    by_cases hwD : w ∈ D
    · by_cases hwA : w ∈ A
      · have hu : {z : ξ | (w,z) ∈ C} = univ :=
          eq_univ_of_forall (fun z => ((H z).mpr hwA).1)
        simp [hu,hwD,hwA]
      · have hz : {z : ξ | (w,z) ∈ C} = ∅ :=
          eq_empty_iff_forall_notMem.mpr (fun z h => hwA ((H z).mp ⟨h,hwD⟩))
        simp [hz,hwD,hwA]
    · have hnotA : w ∉ A := fun hA =>
        hwD (((H (Classical.choice (inferInstance : Nonempty ξ))).mpr hA).2)
      simp [hwD,hnotA]
  apply Kyprianou.Ch10.LampertiRepair.product_compensated_history_identity_from_early_and_late_sections P Q D C hD hC M N hM hN
  · rw [e,e,integral_congr_ae hMmean,integral_congr_ae hNmean]
    exact hEarly
  · exact hLate
