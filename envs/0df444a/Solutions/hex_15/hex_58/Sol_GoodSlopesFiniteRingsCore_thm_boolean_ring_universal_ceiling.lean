-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_boolean_ring_universal_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:13:56.26801+00:00
-- url     : https://prove2.me/submissions/283197cf-59c2-4f64-afd1-e5e3426aa3a6

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution (k : Nat) :
    2 ^ k - (2 - 1) ^ (k - 1) = 2 ^ k - 1 ∧ (2 - 1) ^ k = 1 := by
  simp
