-- Prove2me | solution 1 for UnconditionalPebbling.prop_4_2_indep_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:01:39.425618+00:00
-- url     : https://prove2.me/submissions/5f270420-54fa-4d14-ac0d-1e9d4e3f78c4

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution (n alpha : Nat) (h : 3 * alpha + 1 ≤ n + 1) :
    3 * alpha ≤ n := by
  omega
