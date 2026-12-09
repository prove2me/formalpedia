-- Prove2me | solution 1 for RecoverabilityGeometryV2.wSep_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:48:33.664565+00:00
-- url     : https://prove2.me/submissions/27b7c033-bdb7-4a92-8047-b8b5af215d15

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (i j : Nat) : wSep i j = wSep j i := by
  unfold wSep
  split
  · next h =>
    have h2 : ¬ (j < i) := by omega
    simp [h2]
  · next h =>
    split
    · next h2 => simp
    · next h2 =>
      have heq : i = j := by omega
      subst heq
      simp
