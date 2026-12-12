-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.int_pos_of_intPosBool
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:19:29.185451+00:00
-- url     : https://prove2.me/submissions/0814ae4f-6fce-40c7-8c80-2f98874803a8

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution {a : Int} (h : intPosBool a = true) : 0 < a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [intPosBool] at h
    | succ k => change 0 < ((k + 1 : Nat) : Int); omega
  | negSucc n => simp [intPosBool] at h
