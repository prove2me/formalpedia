-- Prove2me | solution 1 for Kyprianou.Ch06.positiveFirstMarkGenuineTwoPositiveIntensities
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:55:59.551864+00:00
-- url     : https://prove2.me/submissions/73182be4-3109-44f5-bd8c-ecf674c82492

import Mathlib
import Theorems.hex_07.hex_10.Thm_Kyprianou_Ch06_firstMarkTemporalLawProperOverlap
import Theorems.hex_ff.hex_b4.Thm_Kyprianou_Ch06_firstMarkOutsideCylinderIndependenceProperOverlap
import Theorems.hex_61.hex_bd.Thm_Kyprianou_Ch06_firstMarkedPoissonOutsideIndependence
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E)
    (N : Omega → NNReal → Set E → Nat)
    (A : Set E) (firstMark : Omega → Option E)
    (hPPP : IsMarkedPoissonPointProcess P n N)
    (hA : MeasurableSet A)
    (hFinite : n A < ⊤)
    (hMark : ∀ᵐ omega ∂P,
      let sigma : WithTop NNReal :=
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t : NNReal | 0 < t ∧ 0 < N omega t A})
      (sigma = ⊤ → firstMark omega = none) ∧
      (sigma ≠ ⊤ → ∃ x : E,
        firstMark omega = some x ∧ x ∈ A ∧
        0 < N omega (sigma.untopD 0) {x})) :
    let sigma : Omega → WithTop NNReal := fun omega =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ 0 < N omega t A})
    (0 < n A →
      ∀ (m : Nat) (times : Fin m → NNReal)
      (B : Fin m → Set E) (counts : Fin m → Nat)
      (t : NNReal) (C : Set E),
      ¬ Disjoint C A →
      ¬ A ⊆ C →
      n (C ∩ A) ≠ 0 →
      n (A \ C) ≠ 0 →
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Aᶜ ∧ n (B i) < ⊤) →
      MeasurableSet C →
        P {omega | firstMark omega ∈ (some '' C) ∧
          (t : WithTop NNReal) < sigma omega ∧
          (∀ i : Fin m, N omega (times i) (B i) = counts i)} =
          ((n (C ∩ A)) / n A) *
            P {omega | (t : WithTop NNReal) < sigma omega ∧
              (∀ i : Fin m, N omega (times i) (B i) = counts i)})  := by
  intro sigma hRate m times B counts t C hOverlap hProper hPos1 hPos2 hB hC
  have h1 := Kyprianou.Ch06.firstMarkOutsideCylinderIndependenceProperOverlap
    P n N A firstMark hPPP hA hFinite hMark hRate m times B counts t C
    hOverlap hProper hB hC
  have h2 := Kyprianou.Ch06.firstMarkTemporalLawProperOverlap
    P n N A firstMark hPPP hA hFinite hMark hRate t C hOverlap hProper hC
  have h3 := Kyprianou.Ch06.firstMarkedPoissonOutsideIndependence
    P n N A firstMark hPPP hA hFinite hMark m times B counts t hB
  let p := P {omega | ∀ i : Fin m, N omega (times i) (B i) = counts i}
  let q := P {omega | (t : WithTop NNReal) < sigma omega}
  let r := n (C ∩ A) / n A
  exact h1.trans ((congrArg (fun x : ENNReal => x * p) h2).trans
    ((mul_assoc r q p).trans (congrArg (fun x : ENNReal => r * x) h3.symm)))
