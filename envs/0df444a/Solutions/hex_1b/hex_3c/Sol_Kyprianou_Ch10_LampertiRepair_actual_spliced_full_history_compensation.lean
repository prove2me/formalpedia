-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_spliced_full_history_compensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:43:28.729866+00:00
-- url     : https://prove2.me/submissions/cd5b854c-69b7-477f-8b70-b383dee6b94c

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Cylinders
import Theorems.hex_3a.hex_3c.Thm_Kyprianou_Ch10_LampertiRepair_early_splice_cylinder_adapted_versions
import Theorems.hex_1b.hex_cc.Thm_Kyprianou_Ch10_LampertiRepair_spliced_cylinder_compensated_identity_ae
import Theorems.hex_37.hex_eb.Thm_Kyprianou_Ch10_LampertiRepair_compensated_cylinder_identity_extends_to_generated_history

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ β : Type} [m : MeasurableSpace Ω] [MeasurableSpace ξ] [Nonempty ξ]
    [MeasurableSpace β]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (F : Filtration ℝ≥0 m) (H H' : ℝ≥0 → Ω → β)
    (hAdapt : ∀ t, Measurable[F t] (H' t)) (hVersions : ∀ t, H' t =ᵐ[P] H t)
    (V : ℝ≥0 → Ω × ξ → β) (hV : ∀ t, Measurable (V t))
    (L : Ω → ℝ≥0∞) (hL : Measurable L) (a : ℝ≥0)
    (hBefore : ∀ᵐ w ∂P, ∀ (t : ℝ≥0) (z : ξ), (t : ℝ≥0∞) ≤ L w → V t (w,z) = H t w)
    (D' : Set Ω) (hD' : MeasurableSet[F a] D')
    (hW : ∀ᵐ w ∂P, w ∈ D' ↔ (a : ℝ≥0∞) ≤ L w)
    (M N : Ω × ξ → ℝ) (hM : Integrable M (P.prod Q)) (hN : Integrable N (P.prod Q))
    (S R : Ω → ℝ)
    (hMeanM : ∀ᵐ w ∂P, (a : ℝ≥0∞) ≤ L w → (∫ z, M (w,z) ∂Q) = S w)
    (hMeanN : ∀ᵐ w ∂P, (a : ℝ≥0∞) ≤ L w → (∫ z, N (w,z) ∂Q) = R w)
    (hOriginal : ∀ A : Set Ω, MeasurableSet[F a] A → (∫ w in A, S w ∂P) = ∫ w in A, R w ∂P)
    (hCopy : ∀ (T : Finset {r : ℝ≥0 // r ≤ a}) (B : {r : ℝ≥0 // r ≤ a} → Set β),
      (∀ r, MeasurableSet (B r)) →
      ∀ᵐ w ∂P, L w < (a : ℝ≥0∞) →
        let C := {z : ξ | ∀ r ∈ T, V r.1 (w,z) ∈ B r}
        (∫ z in C, M (w,z) ∂Q) = ∫ z in C, N (w,z) ∂Q)
    (C : Set (Ω × ξ)) (hC : MeasurableSet[MeasurableSpace.comap
      (fun p : Ω × ξ => fun i : {r : ℝ≥0 // r ≤ a} => V i.1 p) inferInstance] C) :
    (∫ p in C, M p ∂(P.prod Q)) = ∫ p in C, N p ∂(P.prod Q) := by
  let I := {r : ℝ≥0 // r ≤ a}
  let J (p : Ω × ξ) (r : I) := V r.1 p
  let D := {w | (a : ℝ≥0∞) ≤ L w}
  have hD : MeasurableSet D := measurableSet_le measurable_const hL
  have hJ : Measurable J := measurable_pi_lambda _ (fun r => hV r.1)
  apply Kyprianou.Ch10.LampertiRepair.compensated_cylinder_identity_extends_to_generated_history (P.prod Q) J hJ M N hM hN ?_ C hC
  intro T B hB
  let C₀ := J ⁻¹' ((T : Set I).pi B)
  let B₀ : Set (T → β) := univ.pi (fun i : T => B i.1)
  have hB₀ : MeasurableSet B₀ := by
    change MeasurableSet (univ.pi (fun i : T => B i.1))
    exact MeasurableSet.pi (Set.to_countable _) (fun i _ => hB i.1)
  have hc : MeasurableSet C₀ := hJ (MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => hB i))
  have CForm (w : Ω) (z : ξ) :
      (w,z) ∈ C₀ ↔ (fun i : T => V i.1.1 (w,z)) ∈ B₀ := by
    constructor
    · intro h i
      exact fun _ => h i.1 i.2
    · intro h i hi
      exact h ⟨i,hi⟩ (mem_univ _)
  obtain ⟨A,hA,hAE⟩ := Kyprianou.Ch10.LampertiRepair.early_splice_cylinder_adapted_versions
    (ξ := ξ) P F H' H hAdapt hVersions V L hBefore a D' hD' hW
    (fun i : T => i.1.1) (fun i => i.1.2) B₀ hB₀
  have hEvent : ∀ᵐ w ∂P, ∀ z : ξ, ((w,z) ∈ C₀ ∧ w ∈ D) ↔ w ∈ A :=
    hAE.mono fun w h z => (and_congr_left (fun _ => CForm w z)).trans (h z)
  have hAD : ∀ᵐ w ∂P, w ∈ A → (a : ℝ≥0∞) ≤ L w := hEvent.mono fun w h hA' =>
    ((h (Classical.choice (inferInstance : Nonempty ξ))).mpr hA').2
  have haM : ∀ᵐ w ∂(P.restrict A), (∫ z, M (w,z) ∂Q) = S w := by
    filter_upwards [ae_restrict_of_ae hMeanM,ae_restrict_of_ae hAD,ae_restrict_mem ((F.le a) _ hA)]
      with w hw hd hAw
    exact hw (hd hAw)
  have haN : ∀ᵐ w ∂(P.restrict A), (∫ z, N (w,z) ∂Q) = R w := by
    filter_upwards [ae_restrict_of_ae hMeanN,ae_restrict_of_ae hAD,ae_restrict_mem ((F.le a) _ hA)]
      with w hw hd hAw
    exact hw (hd hAw)
  have hl : ∀ᵐ w ∂(P.restrict Dᶜ),
      (∫ z in {z | (w,z) ∈ C₀}, M (w,z) ∂Q) = ∫ z in {z | (w,z) ∈ C₀}, N (w,z) ∂Q := by
    filter_upwards [ae_restrict_of_ae (hCopy T B hB),ae_restrict_mem hD.compl] with w hw hwD
    have H := hw (lt_of_not_ge (show ¬ (a : ℝ≥0∞) ≤ L w from hwD))
    exact H
  exact Kyprianou.Ch10.LampertiRepair.spliced_cylinder_compensated_identity_ae P Q D A C₀ hD ((F.le a) _ hA)
    hc hEvent M N hM hN S R haM haN (hOriginal A hA) hl
