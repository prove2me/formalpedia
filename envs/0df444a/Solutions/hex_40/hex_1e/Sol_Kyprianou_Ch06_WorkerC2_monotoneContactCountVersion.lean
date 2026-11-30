-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.monotoneContactCountVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:21:40.60033+00:00
-- url     : https://prove2.me/submissions/2d12374f-0859-4ac9-bc14-0cfdf676eb89

import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Replace contact counts on a single null event to ensure global monotonicity. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hComplete : ∀ t A, P A = 0 → MeasurableSet[F t] A)
    (C : Omega → Set NNReal)
    (hFin : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite)
    (hCount : ∀ t, Measurable[F t] (fun w => (C w ∩ Ioc 0 t).ncard)) :
    ∃ N : NNReal → Omega → Nat,
      (∀ t, Measurable[F t] (N t)) ∧
      (∀ w, Monotone (fun t => N t w)) ∧
      (∀ᵐ w ∂P, ∀ t, N t w = (C w ∩ Ioc 0 t).ncard) ∧
      (∀ w t, ∀ᶠ u in nhdsWithin t (Ici t), N u w = N t w) := by
  classical
  let A : Set Omega := {w | ¬ ∀ t, (C w ∩ Ioc 0 t).Finite}
  have hA : P A = 0 := ae_iff.mp hFin
  let N : NNReal → Omega → Nat := fun t w =>
    if w ∈ A then 0 else (C w ∩ Ioc 0 t).ncard
  refine ⟨N,?_,?_,?_,?_⟩
  · intro t
    exact measurable_const.piecewise (hComplete t A hA) (hCount t)
  · intro w
    by_cases hw : w ∈ A
    · simp [N,hw,monotone_const]
    · have hf : ∀ t, (C w ∩ Ioc 0 t).Finite := by simpa [A] using hw
      have hh := Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths (C w) hf (fun _ => 0)
      simpa [N,hw] using hh.1
  · filter_upwards [hFin] with w hw t
    simp [N,A,hw]
  · intro w t
    by_cases hw : w ∈ A
    · simp [N,hw]
    · have hf : ∀ t, (C w ∩ Ioc 0 t).Finite := by simpa [A] using hw
      have hh := Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths (C w) hf (fun _ => 0)
      filter_upwards [hh.2.2.2.2 t] with u hu
      simpa [N,hw] using hu.1
