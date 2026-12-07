-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.compensated_cylinder_identity_extends_to_generated_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:46:21.276301+00:00
-- url     : https://prove2.me/submissions/34878e4d-9b1e-44b3-a266-559c92255699

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory MeasurableSpace Set Function
set_option autoImplicit false

theorem solution {Ω I S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → I → S) (hX : Measurable X)
    (F G : Ω → ℝ) (hF : Integrable F P) (hG : Integrable G P)
    (hTest : ∀ (T : Finset I) (B : I → Set S), (∀ i, MeasurableSet (B i)) →
      (∫ w in X ⁻¹' ((T : Set I).pi B), F w ∂P) =
        ∫ w in X ⁻¹' ((T : Set I).pi B), G w ∂P)
    (A : Set Ω)
    (hA : MeasurableSet[MeasurableSpace.comap X MeasurableSpace.pi] A) :
    (∫ w in A, F w ∂P) = ∫ w in A, G w ∂P := by
  obtain ⟨B,hB,rfl⟩ := hA
  have hTotal : (∫ w, F w ∂P) = ∫ w, G w ∂P := by
    simpa using hTest ∅ (fun _ => univ) (fun _ => MeasurableSet.univ)
  let C := squareCylinders (fun _ : I => {B : Set S | MeasurableSet B})
  have hGen : (MeasurableSpace.pi : MeasurableSpace (I → S)) = generateFrom C :=
    generateFrom_squareCylinders.symm
  have hPi : IsPiSystem C :=
    isPiSystem_squareCylinders (fun _ => isPiSystem_measurableSet) (fun _ => MeasurableSet.univ)
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ =>
      (∫ w in X ⁻¹' B, F w ∂P) = ∫ w in X ⁻¹' B, G w ∂P)
    hGen hPi ?_ ?_ ?_ ?_ B hB
  · simp
  · rintro _ ⟨T,D,hD,rfl⟩
    exact hTest T D (fun i => hD i (mem_univ i))
  · intro B hBm h
    rw [preimage_compl]
    rw [← integral_add_compl (hX hBm) hF, ← integral_add_compl (hX hBm) hG] at hTotal
    linarith
  · intro B hD hBm h
    have hm (i : ℕ) : MeasurableSet (X ⁻¹' B i) := hX (hBm i)
    have hd : Pairwise (Disjoint on (fun i => X ⁻¹' B i)) :=
      fun i j hij => (hD hij).preimage X
    rw [preimage_iUnion,
      integral_iUnion hm hd hF.integrableOn,
      integral_iUnion hm hd hG.integrableOn]
    exact tsum_congr h
