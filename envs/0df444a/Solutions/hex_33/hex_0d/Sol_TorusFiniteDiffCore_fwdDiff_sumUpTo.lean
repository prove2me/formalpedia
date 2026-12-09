-- Prove2me | solution 1 for TorusFiniteDiffCore.fwdDiff_sumUpTo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:35:55.840197+00:00
-- url     : https://prove2.me/submissions/b266a1e7-c580-449b-8aea-e8af7900cf82

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC
import Theorems.hex_3c.hex_a9.Thm_TorusFiniteDiffCore_fwdDiff_linear
import Theorems.hex_20.hex_38.Thm_TorusFiniteDiffCore_fwdDiff_zero

open TorusFiniteDiffCore

theorem solution (k n : Nat) (F : Nat → Int → Int) (x : Int) :
    fwdDiff k (fun t => sumUpTo n (fun j => F j t)) x =
      sumUpTo n (fun j => fwdDiff k (F j) x) := by
  induction n with
  | zero =>
    unfold sumUpTo
    exact fwdDiff_zero k x
  | succ n ih =>
    unfold sumUpTo
    have hlin := (fwdDiff_linear k (fun t => sumUpTo n (fun j => F j t)) (F n) 1 x).1
    rw [hlin, ih]
