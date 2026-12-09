-- Prove2me | solution 1 for TorusFiniteDiffCore.fwdDiff_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:35:38.956208+00:00
-- url     : https://prove2.me/submissions/bd867cbf-6e36-4311-8f83-e3ba6904702f

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC
import Theorems.hex_60.hex_f6.Thm_TorusFiniteDiffCore_fwdDiff_succ_inner
import Theorems.hex_20.hex_38.Thm_TorusFiniteDiffCore_fwdDiff_zero

open TorusFiniteDiffCore

theorem solution (k : Nat) (c x : Int) :
    fwdDiff (k + 1) (fun _ => c) x = 0 := by
  rw [fwdDiff_succ_inner]
  have hsub : (fun _ : Int => c - c) = (fun _ : Int => (0 : Int)) := by
    funext _; omega
  rw [hsub]
  exact fwdDiff_zero k x
