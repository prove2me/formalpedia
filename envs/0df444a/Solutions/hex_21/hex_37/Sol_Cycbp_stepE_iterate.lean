-- Prove2me | solution 1 for Cycbp.stepE_iterate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:53:18.981189+00:00
-- url     : https://prove2.me/submissions/6b3f6ebf-aa35-4b89-8bfd-b6dbae91b522

import Definitions.hex_a9.hex_aa.Def_Cycbp_ChordE
import Theorems.hex_a4.hex_b3.Thm_Cycbp_stepE

open Cycbp SimpleGraph

theorem solution {k j i t : Nat} (hk5 : 5 ≤ k) (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    (hi : 1 ≤ i) (ht : j + 2 * (i + t) + 3 ≤ k) (H : HoldsCl k j i (by omega)) :
    HoldsCl k j (i + t) (by omega) := by
  induction t with
  | zero => exact H
  | succ n ih =>
    have h1 : j + 2 * (i + n) + 3 ≤ k := by omega
    have H' := ih h1 (by omega)
    have := Cycbp.stepE (k := k) (j := j) (i := i + n) hk5 hj2 hje (by omega) h1 H'
    simpa [Nat.add_assoc] using this
