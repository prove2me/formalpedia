-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.fixedRawGreedyMeshFormula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:12:38.899144+00:00
-- url     : https://prove2.me/submissions/7e2f73fa-0d51-4632-8976-662b8617d537

import Mathlib
import Theorems.hex_75.hex_35.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactOnCompleteSpace
import Theorems.hex_d1.hex_c2.Thm_Kyprianou_Ch06_WorkerC1_rawGreedyMeshFunctional
import Theorems.hex_82.hex_5c.Thm_Kyprianou_Ch06_WorkerC1_realLevyOfEqualRawPathLaw
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (D0 : Set NNReal) (hDc : D0.Countable) (hDd : Dense D0) (hD0 : (0 : NNReal) ∈ D0)
    (d : Nat → NNReal) :
    let g (t : NNReal) (z : NNReal → Real) := max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
    let G (q : ℚ≥0) (z : NNReal → Real) : WithTop NNReal :=
      ⨆ n : Nat, ⨅ r : ℚ≥0,
        if (q : NNReal) ≤ (r : NNReal) ∧ -(1 / ((n : Real)+1)) < z (r : NNReal) - g (r : NNReal) z
        then ((r : NNReal) : WithTop NNReal) else ⊤
    let H (n : Nat) : Nat → (NNReal → Real) → WithTop NNReal :=
      Nat.rec (fun _ => 0) (fun _ prev z => ⨅ q : ℚ≥0,
        if prev z + (d n : WithTop NNReal) < ((q : NNReal) : WithTop NNReal) then G q z else ⊤)
    (∀ n i, Measurable (H n i)) ∧
      (∀ᵐ w ∂P, ∀ n i, H n i (fun t => X t w) =
        Nat.rec (0 : WithTop NNReal)
          (fun _ prev => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | prev + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) i) := by
  classical
  let Q := P.completion
  let Y : NNReal → NullMeasurableSpace Omega P → Real := fun t w => X t w
  letI : IsProbabilityMeasure Q := ⟨by change P univ = 1; exact measure_univ⟩
  have hYm (t : NNReal) : Measurable (Y t) := by
    intro B hB
    exact (hX.1 t hB).nullMeasurableSet
  have hLaw : Measure.map (fun w t => Y t w) Q = Measure.map (fun w t => X t w) P := by
    ext B hB
    rw [Measure.map_apply (measurable_pi_lambda _ hYm) hB,
      Measure.map_apply (measurable_pi_lambda _ hX.1) hB]
    rfl
  have hY : IsRealLevyProcess Q Y :=
    WorkerC1.realLevyOfEqualRawPathLaw P Q X Y hX hYm hX.2.2.2.2 hLaw
  let g (t : NNReal) (z : NNReal → Real) := max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
  let G (q : ℚ≥0) (z : NNReal → Real) : WithTop NNReal :=
    ⨆ n : Nat, ⨅ r : ℚ≥0,
      if (q : NNReal) ≤ (r : NNReal) ∧ -(1 / ((n : Real)+1)) < z (r : NNReal) - g (r : NNReal) z
      then ((r : NNReal) : WithTop NNReal) else ⊤
  have hG (q : ℚ≥0) : Measurable (G q) :=
    (WorkerC1.canonicalDelayedContactOnCompleteSpace Q Y hY q D0 hDc hDd hD0).1
  have hEq : ∀ᵐ w ∂P, ∀ q : ℚ≥0, G q (fun t => X t w) =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | (q : NNReal) ≤ r ∧ r ∈ MaximumContactTimes X w}) := by
    apply ae_all_iff.mpr
    intro q
    exact (WorkerC1.canonicalDelayedContactOnCompleteSpace Q Y hY q D0 hDc hDd hD0).2.mono
      (fun w hw => hw.1)
  let H (n : Nat) : Nat → (NNReal → Real) → WithTop NNReal :=
    Nat.rec (fun _ => 0) (fun _ prev z => ⨅ q : ℚ≥0,
      if prev z + (d n : WithTop NNReal) < ((q : NNReal) : WithTop NNReal) then G q z else ⊤)
  change (∀ n i, Measurable (H n i)) ∧ _
  constructor
  · intro n
    exact (WorkerC1.rawGreedyMeshFunctional P (fun w t => X t w)
      (MaximumContactTimes X) G hG hEq (d n)).1
  · have he (n : Nat) := (WorkerC1.rawGreedyMeshFunctional P (fun w t => X t w)
      (MaximumContactTimes X) G hG hEq (d n)).2
    filter_upwards [ae_all_iff.mpr he] with w hw
    intro n i
    have hh := hw n i
    change H n i (fun t => X t w) = _ at hh
    change H n i (fun t => X t w) = _
    rw [hh]
    clear hh
    induction i with
    | zero => rfl
    | succ i ih =>
      change sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | (Nat.rec (fun _ : Omega => (0 : WithTop NNReal)) (fun _ prev v =>
          sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | prev v + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X v})) i w)
          + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w}) = _
      rw [ih]
