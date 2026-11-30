-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshOnCompleteSpaces
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:17:00.505605+00:00
-- url     : https://prove2.me/submissions/2b71d9a7-6291-4987-b8b7-4276eec49147

import Theorems.hex_75.hex_35.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactOnCompleteSpace
import Theorems.hex_d1.hex_c2.Thm_Kyprianou_Ch06_WorkerC1_rawGreedyMeshFunctional
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (d : Nat → NNReal) :
    ∃ H : Nat → Nat → (NNReal → Real) → WithTop NNReal,
      (∀ n i, Measurable (H n i)) ∧
      ∀ (Q : Measure Omega) [IsProbabilityMeasure Q] [Q.IsComplete]
        (Y : NNReal → Omega → Real), IsRealLevyProcess Q Y →
        ∀ᵐ w ∂Q, ∀ n i,
          H n i (fun t => Y t w) =
            Nat.rec (0 : WithTop NNReal)
              (fun _ prev => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
                {r | prev + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
                  r ∈ MaximumContactTimes Y w})) i := by
  classical
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let D0 := insert 0 D
  have hD0c : D0.Countable := hDc.insert 0
  have hD0d : Dense D0 := hDd.mono (Set.subset_insert _ _)
  have hD00 : (0 : NNReal) ∈ D0 := Set.mem_insert _ _
  let g (t : NNReal) (z : NNReal → Real) : Real :=
    max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
  let G (q : ℚ≥0) (z : NNReal → Real) : WithTop NNReal :=
    ⨆ n : Nat, ⨅ r : ℚ≥0,
      if (q : NNReal) ≤ (r : NNReal) ∧ -(1 / ((n : Real)+1)) < z (r : NNReal) - g (r : NNReal) z
      then ((r : NNReal) : WithTop NNReal) else ⊤
  have hG (q : ℚ≥0) : Measurable (G q) :=
    (WorkerC1.canonicalDelayedContactOnCompleteSpace P X hX q D0 hD0c hD0d hD00).1
  have hEq (Q : Measure Omega) [IsProbabilityMeasure Q] [Q.IsComplete]
      (Y : NNReal → Omega → Real) (hY : IsRealLevyProcess Q Y) :
      ∀ᵐ w ∂Q, ∀ q : ℚ≥0, G q (fun t => Y t w) =
        sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | (q : NNReal) ≤ r ∧ r ∈ MaximumContactTimes Y w}) := by
    apply ae_all_iff.mpr
    intro q
    exact (WorkerC1.canonicalDelayedContactOnCompleteSpace Q Y hY q D0 hD0c hD0d hD00).2.mono
      (fun w hw => hw.1)
  let H (n : Nat) : Nat → (NNReal → Real) → WithTop NNReal :=
    Nat.rec (fun _ => 0) (fun _ prev z => ⨅ q : ℚ≥0,
      if prev z + (d n : WithTop NNReal) < ((q : NNReal) : WithTop NNReal) then G q z else ⊤)
  refine ⟨H,?_,?_⟩
  · intro n
    exact (WorkerC1.rawGreedyMeshFunctional P (fun w t => X t w)
      (MaximumContactTimes X) G hG (hEq P X hX) (d n)).1
  · intro Q _ _ Y hY
    have he (n : Nat) := (WorkerC1.rawGreedyMeshFunctional Q (fun w t => Y t w)
      (MaximumContactTimes Y) G hG (hEq Q Y hY) (d n)).2
    filter_upwards [ae_all_iff.mpr he] with w hw
    intro n i
    have hh := hw n i
    change H n i (fun t => Y t w) = _ at hh
    rw [hh]
    clear hh
    induction i with
    | zero => rfl
    | succ i ih =>
      change sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | (Nat.rec (fun _ : Omega => (0 : WithTop NNReal)) (fun _ prev v =>
          sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | prev v + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes Y v})) i w)
          + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes Y w}) = _
      rw [ih]
