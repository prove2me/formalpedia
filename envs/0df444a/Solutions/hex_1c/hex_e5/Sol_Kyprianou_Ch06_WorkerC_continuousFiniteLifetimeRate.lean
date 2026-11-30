-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousFiniteLifetimeRate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:12:41.373226+00:00
-- url     : https://prove2.me/submissions/ed45ae15-c039-4118-add1-7b49884f92e2

import Theorems.hex_01.hex_28.Thm_Kyprianou_Ch06_WorkerC_ladderObservablesMeasurable
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_bc.hex_63.Thm_Kyprianou_Ch06_WorkerC_continuousLadderSurvivalMultiplicative
import Theorems.hex_a8.hex_ba.Thm_Kyprianou_Ch06_WorkerC_finiteLifetimeMultiplicativeSurvivalExp
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hFinite : ∀ᵐ w ∂P, sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ) ≠ ⊤) :
    ∃ q : Real, 0 < q ∧ ∀ t : NNReal,
      P {w | (t : WithTop NNReal) < sSup ((fun u : NNReal => (L u w : WithTop NNReal)) '' Set.univ)} =
        ENNReal.ofReal (Real.exp (-q * (t : Real))) := by
  classical
  let T : Omega → WithTop NNReal := fun w =>
    sSup ((fun u : NNReal => (L u w : WithTop NNReal)) '' Set.univ)
  have hT : Measurable T :=
    (Kyprianou.Ch06.WorkerC.ladderObservablesMeasurable P F X L hX hLocal hComplete hAdapted hIndependentOfPast).1
  have he (r : NNReal) : {w | (r : WithTop NNReal) < T w} =
      {w | inverseLocalTime L r w ≠ ⊤} := by
    ext w
    exact (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r
  have hMul (s t : NNReal) : P {w | ((s+t : NNReal) : WithTop NNReal) < T w} =
      P {w | (s : WithTop NNReal) < T w} * P {w | (t : WithTop NNReal) < T w} := by
    simp only [he]
    exact Kyprianou.Ch06.WorkerC.continuousLadderSurvivalMultiplicative P F X L hX hLocal hComplete hCont s t
  have hPos : ∃ t : NNReal, 0 < t ∧ 0 < P {w | (t : WithTop NNReal) < T w} := by
    obtain ⟨u,hu⟩ := hLocal.2.2.2.2.1
    let d (n : Nat) : NNReal := 1 / ((n : NNReal) + 1)
    let A (n : Nat) : Set Omega := {w | (d n : WithTop NNReal) < T w}
    have hsub : {w | L u w ≠ 0} ⊆ ⋃ n : Nat, A n := by
      intro w hw
      have hp : 0 < L u w := pos_iff_ne_zero.mpr hw
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hp
      refine Set.mem_iUnion.mpr ⟨n,?_⟩
      exact (WithTop.coe_lt_coe.mpr hn).trans_le (le_sSup ⟨u,Set.mem_univ _,rfl⟩)
    by_contra! h
    have hz (n : Nat) : P (A n) = 0 := by
      exact le_antisymm (h (d n) (by dsimp [d]; positivity)) bot_le
    have hzero := measure_mono_null hsub (measure_iUnion_null hz)
    exact (ne_of_gt hu) hzero
  exact Kyprianou.Ch06.WorkerC.finiteLifetimeMultiplicativeSurvivalExp P T hT hPos hFinite hMul
