-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshPotentialBaseProperties
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T22:12:35.699842+00:00
-- url     : https://prove2.me/submissions/cf6b2fa6-8e13-4f07-ae13-175ce99dbb13

import Mathlib
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_89.hex_e8.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshUnitMeanPotential
import Theorems.hex_fb.hex_16.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshMeasurableIntegrable
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega), (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧ ∀ i : Fin k,
        X (s + times i) omega - X s omega ∈ A i} =
      P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d c : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hc : ∀ n, 0 < c n) (hclim : Tendsto c atTop (nhds 0))
    (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) '' 
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
      Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal) :
    let D (n i : Nat) (w : Omega) : Real :=
      if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
    let V (n : Nat) (w : Omega) : Real := (c n : Real) * ∑' i, D n i w
    let Z (n : Nat) (t : NNReal) (w : Omega) : Real :=
      (c n : Real) * ∑' i, if T n i w ≤ (t : WithTop NNReal) then D n i w else 0
    (∀ n, Integrable (V n) P ∧ Integrable (fun w => (V n w)^2) P ∧
      (∫ w, V n w ∂P) = 1) ∧
    (∀ n t, Measurable[F t] (Z n t) ∧ Integrable (Z n t) P) := by
  let D (n i : Nat) (w : Omega) : Real :=
    if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
  let V (n : Nat) (w : Omega) : Real := (c n : Real) * ∑' i, D n i w
  let Z (n : Nat) (t : NNReal) (w : Omega) : Real :=
    (c n : Real) * ∑' i, if T n i w ≤ (t : WithTop NNReal) then D n i w else 0
  obtain ⟨H,hHm,hRawT,hRestart⟩ :=
    WorkerC1.commonRawGreedyMeshRestart P F X hX hF hComplete hAdapted
      hIndependentOfPast d T hT0 hRec
  have hstep (n i : Nat) (w : Omega) :
      T n i w + (d n : WithTop NNReal) ≤ T n (i+1) w := by
    rw [hRec n i w]
    apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact hr.1.le
  have hMean := WorkerC1.greedyMeshUnitMeanPotential P F X hX hF hComplete
    hAdapted hIndependentOfPast d c T hd hc hclim hT0 hRec hStop hNorm
    H hHm hRawT hRestart
  have hMeas (n : Nat) := WorkerC1.discountedMeshMeasurableIntegrable
    P F hF.1 (d n) (c n) (hd n) (T n) (hStop n)
    (fun i w => hstep n i w)
  constructor
  · intro n
    refine ⟨(hMeas n).2.2.1, (hMeas n).2.2.2.1, ?_⟩
    simpa [V,D] using hMean n
  · intro n t
    exact (hMeas n).2.2.2.2 t
