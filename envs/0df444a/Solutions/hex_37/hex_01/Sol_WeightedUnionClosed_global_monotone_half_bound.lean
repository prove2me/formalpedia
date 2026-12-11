-- Prove2me | solution 1 for WeightedUnionClosed.global_monotone_half_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:40:45.115222+00:00
-- url     : https://prove2.me/submissions/539341c1-44df-426b-8de3-aab3270103e9

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (N : Nat) (wWithout wWith : Nat → Nat)
    (hmon : ∀ i, i < N → wWithout i ≤ wWith i) :
    sumRange (fun i => wWithout i + wWith i) N ≤ 2 * sumRange wWith N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h1 := ih fun i hi => hmon i (Nat.lt_succ_of_lt hi)
    have h2 := hmon k (Nat.lt_succ_self k)
    show sumRange (fun i => wWithout i + wWith i) k + (wWithout k + wWith k) ≤ 2 * (sumRange wWith k + wWith k)
    omega
