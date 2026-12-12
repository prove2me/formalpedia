-- Prove2me | solution 1 for WignerRenyiHermite.zEval_zNorm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:24:25.052051+00:00
-- url     : https://prove2.me/submissions/9ff68248-8e2f-4e66-a1b0-63c7c4ae8b02

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (a : ZPair) : zEval (zNorm a) = zEval a := by
  unfold zNorm zEval
  cases h : Nat.ble a.neg a.pos
  · have hlt : a.pos < a.neg := Nat.lt_of_not_le (by intro hle; have := Nat.ble_eq.mpr hle; rw [h] at this; cases this)
    have h1 : ((a.neg - a.pos : Nat) : Int) = (a.neg : Int) - (a.pos : Int) := Int.ofNat_sub (by omega)
    simp [h1]; omega
  · have hle : a.neg ≤ a.pos := Nat.ble_eq.mp h
    have h1 : ((a.pos - a.neg : Nat) : Int) = (a.pos : Int) - (a.neg : Int) := Int.ofNat_sub hle
    simp [h1]
