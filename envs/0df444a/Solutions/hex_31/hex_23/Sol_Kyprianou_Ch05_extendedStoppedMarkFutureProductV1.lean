-- Prove2me | solution 1 for Kyprianou.Ch05.extendedStoppedMarkFutureProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:48:18.699321+00:00
-- url     : https://prove2.me/submissions/493d211e-f08e-4871-a112-7c740e9279d6

import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The Chapter 3 restricted strong-Markov law gives each stopped-mark rectangle times the fresh path law. Product-measure uniqueness assembles the joint law for an arbitrary measurable mark. -/
theorem solution
    {Omega B : Type} [MeasurableSpace Omega] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → ℝ) (hX : IsLevyProcess X P)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (t : Omega → NNReal) (ht : ∀ w, tau w ≠ ⊤ → tau w = (t w : WithTop NNReal))
    (A : Set Omega) (hA : ∀ s : NNReal, MeasurableSet[F s]
      (A ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (I : Omega → B) (hI : Measurable I)
    (hStopped : ∀ C : Set B, MeasurableSet C → ∀ s : NNReal,
      MeasurableSet[F s] (I ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)})) :
    let D := A ∩ {w | tau w ≠ ⊤}
    let Y := fun w u => X (t w + u) w - X (t w) w
    Measure.map (fun w => (I w,Y w)) (P.restrict D) =
      (Measure.map I (P.restrict D)).prod (Measure.map (fun w u => X u w) P) := by
  classical
  let O : Set Omega := {w | tau w ≠ ⊤}
  let D := A ∩ O
  let Y : Omega → (NNReal → ℝ) := fun w u => X (t w+u) w-X (t w) w
  let V : Omega → (NNReal → ℝ) := fun w u => X u w
  have hV : AEMeasurable V P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P X hX.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X hX)
  letI : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV
  have h := Kyprianou.Ch03.strongMarkovExtendedRestrictedPathV1 P F X hX hNatural
    (Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P F X hX hNatural) tau hTau t ht
  have hY : AEMeasurable Y (P.restrict D) :=
    h.1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hLaw (C : Set B) (hC : MeasurableSet C) :
      Measure.map Y (P.restrict (I ⁻¹' C ∩ D)) =
        P (I ⁻¹' C ∩ D) • P.map V := by
    have hs (s : NNReal) : MeasurableSet[F s]
        ((I ⁻¹' C ∩ A) ∩ {w | tau w ≤ (s : WithTop NNReal)}) := by
      have he : (I ⁻¹' C ∩ A) ∩ {w | tau w ≤ (s : WithTop NNReal)} =
          (I ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)}) ∩
          (A ∩ {w | tau w ≤ (s : WithTop NNReal)}) := by ext w; simp; tauto
      rw [he]
      exact (hStopped C hC s).inter (hA s)
    simpa only [D,O,inter_assoc] using h.2 (I ⁻¹' C ∩ A) hs
  change Measure.map (fun w => (I w,Y w)) (P.restrict D) =
    (Measure.map I (P.restrict D)).prod (P.map V)
  symm
  apply Measure.prod_eq
  intro C E hC hE
  have hY' : AEMeasurable Y (P.restrict (I ⁻¹' C ∩ D)) :=
    hY.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hIE : AEMeasurable (fun w => (I w,Y w)) (P.restrict D) := hI.aemeasurable.prodMk hY
  rw [Measure.map_apply_of_aemeasurable hIE (hC.prod hE),
    Measure.map_apply hI hC, Measure.restrict_apply (hI hC)]
  have hv := congrArg (fun m : Measure (NNReal → ℝ) => m E) (hLaw C hC)
  rw [Measure.map_apply_of_aemeasurable hY' hE,Measure.smul_apply,smul_eq_mul] at hv
  rw [Measure.restrict_apply₀ (hY'.nullMeasurable hE)] at hv
  rw [Measure.restrict_apply₀ (hIE.nullMeasurable (hC.prod hE))]
  rw [← hv]
  congr 1
  ext w
  simp [and_assoc,and_left_comm,and_comm]

