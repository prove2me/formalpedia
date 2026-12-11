-- Prove2me | solution 1 for Airr_9CEV3D.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:52:40.208397+00:00
-- url     : https://prove2.me/submissions/aea452ff-cbee-474b-93f4-0919192dbd29

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_d4.hex_29.Thm_Airr_9CEV3D_binom_lt

open Airr_9CEV3D

theorem solution (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [binom, ih, binom_lt (Nat.lt_succ_self n)]
