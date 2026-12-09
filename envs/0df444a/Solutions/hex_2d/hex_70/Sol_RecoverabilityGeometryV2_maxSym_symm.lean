-- Prove2me | solution 1 for RecoverabilityGeometryV2.maxSym_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:49:13.566995+00:00
-- url     : https://prove2.me/submissions/2b21410d-7f85-47ca-a11d-c26bb489a4e8

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (d : Nat -> Nat -> Int) (i j : Nat) :
    maxSym d i j = maxSym d j i := by
  unfold maxSym
  split <;> split <;> omega
