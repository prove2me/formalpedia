-- Prove2me | solution 1 for Airr_9CEV3D.binom_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:52:56.946268+00:00
-- url     : https://prove2.me/submissions/9b3bffda-4bf8-42cb-a43a-383e15b9c853

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_a6.hex_0a.Thm_Airr_9CEV3D_binom_zero

open Airr_9CEV3D

theorem solution (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [binom, binom_zero, ih]
    omega
