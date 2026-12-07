-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.encoded_terminal_ray_as_killed_readout
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:57:26.793236+00:00
-- url     : https://prove2.me/submissions/8d935c91-6348-4461-a3b8-d1efbb06a42d

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (V : Time → Option ℝ) (L : Mass)
    (hRay : ∀ t : Time, (encodeKilled (V t)).2 ≠ 0 ↔ L ≤ (t : Mass)) :
    V = fun t => Killing.atLifetime
      (fun s (_ : Unit) => (encodeKilled (V s)).1) (fun _ : Unit => L) t () := by
  funext t
  by_cases ht : (t : Mass) < L
  · have h := fun hh : (encodeKilled (V t)).2 ≠ 0 => ht.not_ge ((hRay t).mp hh)
    cases e : V t with
    | none => exact (h (by simp [e,encodeKilled])).elim
    | some a => simp [e,Killing.atLifetime,encodeKilled,ht]
  · have h := (hRay t).mpr (le_of_not_gt ht)
    cases e : V t with
    | none => simp [e,Killing.atLifetime,ht]
    | some a => exact (h (by simp [e,encodeKilled])).elim
