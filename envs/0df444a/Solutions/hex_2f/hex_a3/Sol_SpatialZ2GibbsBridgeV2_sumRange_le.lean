-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sumRange_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:53:26.79117+00:00
-- url     : https://prove2.me/submissions/a9f6d3f4-69f7-4d63-af53-fd18bacb8a26

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) : sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega
