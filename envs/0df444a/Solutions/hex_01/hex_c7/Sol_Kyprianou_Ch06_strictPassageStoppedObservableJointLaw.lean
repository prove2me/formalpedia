-- Prove2me | solution 1 for Kyprianou.Ch06.strictPassageStoppedObservableJointLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:42:01.466367+00:00
-- url     : https://prove2.me/submissions/16436d7f-7a37-4c68-9865-ad34e297ac2b

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch03

/-- The extended strong Markov indicator law implies the product law for every stopped observable. -/
theorem solution
    {Omega S : Type} [MeasurableSpace Omega] [MeasurableSpace S]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → ℝ)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hNatural : IsCompletedNaturalFiltration P X F)
    (tau : Omega → WithTop NNReal)
    (hTau : IsStoppingTime F tau)
    (finiteTime : Omega → NNReal)
    (hFiniteTime : ∀ omega, tau omega ≠ ⊤ →
      tau omega = (finiteTime omega : WithTop NNReal))
    (U : Omega → S)
    (hU : Measurable U)
    (hStopped : ∀ C : Set S, MeasurableSet C → ∀ s : NNReal,
      MeasurableSet[F s] (U ⁻¹' C ∩ {omega | tau omega ≤ (s : WithTop NNReal)}))
    (hV : Measurable (fun (omega : Omega) (u : NNReal) =>
      X (finiteTime omega + u) omega - X (finiteTime omega) omega)) :
    let m := P.restrict {omega | tau omega ≠ ⊤}
    Measure.map (fun omega : Omega => (U omega, fun u : NNReal =>
      X (finiteTime omega + u) omega - X (finiteTime omega) omega)) m =
      (Measure.map U m).prod (Measure.map (fun omega : Omega => fun u : NNReal => X u omega) P) := by
  dsimp only
  let m := P.restrict {omega | tau omega ≠ ⊤}
  let V : Omega → NNReal → ℝ := fun omega u =>
    X (finiteTime omega + u) omega - X (finiteTime omega) omega
  let n := Measure.map (fun omega : Omega => fun u : NNReal => X u omega) P
  change Measure.map (fun omega => (U omega,V omega)) m = (Measure.map U m).prod n
  symm
  apply Measure.prod_eq
  intro C B hC hB
  let A := U ⁻¹' C
  let I := Set.indicator A (fun _ : Omega => (1:ℝ))
  have hA : MeasurableSet A := hU hC
  have hI : Measurable I := measurable_const.indicator hA
  have hInd : I ⁻¹' ({1} : Set ℝ) = A := by
    ext w
    by_cases hw : w ∈ A <;> simp [I,hw]
  have hLaw := strongMarkovAtExtendedStoppingTime P F X hX hNatural tau hTau
    finiteTime (fun w hw => hFiniteTime w (by simpa using hw)) A (hStopped C hC)
  simp only [bne_iff_ne] at hLaw
  change Measure.map (fun w => (I w,V w)) m = (Measure.map I m).prod n at hLaw
  have hRect := congrArg (fun Q : Measure (ℝ × (NNReal → ℝ)) =>
    Q (({1}:Set ℝ) ×ˢ B)) hLaw
  rw [Measure.map_apply (hI.prodMk hV) ((measurableSet_singleton 1).prod hB),
    Measure.prod_prod,Measure.map_apply hI (measurableSet_singleton 1)] at hRect
  have hPre : (fun w => (I w,V w)) ⁻¹' (({1}:Set ℝ) ×ˢ B) =
      A ∩ V ⁻¹' B := by
    ext w
    change I w ∈ ({1}:Set ℝ) ∧ V w ∈ B ↔ w ∈ A ∧ V w ∈ B
    rw [← hInd]
    rfl
  rw [hPre,hInd] at hRect
  rw [Measure.map_apply (hU.prodMk hV) (hC.prod hB),Measure.map_apply hU hC]
  exact hRect
