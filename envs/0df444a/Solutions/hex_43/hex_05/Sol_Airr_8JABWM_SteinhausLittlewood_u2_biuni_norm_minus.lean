-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.u2_biuni_norm_minus
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:14:15.626016+00:00
-- url     : https://prove2.me/submissions/02ef07ed-41e5-45be-9917-191e32d138c0

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (c s d : Int) (h : c * c + s * s = d * d) :
    (⟨c, -s⟩ : GInt).normSq = d * d ∧ (⟨-s, -c⟩ : GInt).normSq = d * d := by
  dsimp [GInt.normSq]
  have hns : (-s) * (-s) = s * s := Int.neg_mul_neg s s
  have hnc : (-c) * (-c) = c * c := Int.neg_mul_neg c c
  have hc : s * s + c * c = c * c + s * s := Int.add_comm (s * s) (c * c)
  constructor <;> omega
