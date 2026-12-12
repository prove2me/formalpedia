-- Prove2me | solution 1 for Airr_8BJV10.kraus_residue_partition_13_of_16
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:37:20.078524+00:00
-- url     : https://prove2.me/submissions/932787ca-c56d-4037-9f33-98e70bf35a40

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem solution :
    ∀ x y : Fin 12,
      ¬(x.val % 2 = 0 ∧ y.val % 2 = 0) →
      ¬(x.val % 3 = 0 ∧ y.val % 3 = 0) →
      ((x.val ^ 3 + y.val ^ 6) % 2 = 0) ∨
      ((x.val ^ 3 + y.val ^ 6) % 3 = 0) ∨
      (x.val % 4 = 2) ∨
      (x.val % 4 = 0 ∧ y.val % 3 = 0) ∨
      (y.val % 2 = 0 ∧ y.val % 3 ≠ 0 ∧ (x.val ^ 3 + y.val ^ 6) % 3 ≠ 0) ∨
      (x.val % 4 = 0 ∧ y.val % 3 ≠ 0 ∧ (x.val ^ 3 + y.val ^ 6) % 3 ≠ 0) ∨
      (y.val % 6 = 0) := by
  decide
