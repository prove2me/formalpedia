-- Prove2me | solution 1 for RecoverabilityGeometryV2.maxSym_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:49:30.365964+00:00
-- url     : https://prove2.me/submissions/749b8863-9558-42da-bf2a-5397ca56fa19

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (d : Nat -> Nat -> Int) (hnn : ∀ u v, d u v >= 0) (i j : Nat) :
    maxSym d i j >= 0 := by
  unfold maxSym
  have h1 := hnn i j
  have h2 := hnn j i
  split <;> omega
