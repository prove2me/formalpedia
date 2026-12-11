-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.GInt.normSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:11:37.42306+00:00
-- url     : https://prove2.me/submissions/3b426577-5931-44e9-9e1b-2ea0786fad44

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM
import Theorems.hex_22.hex_e6.Thm_Airr_8JABWM_SteinhausLittlewood_GInt_int_sq_nonneg

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (a : GInt) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 : 0 ≤ a.re * a.re := int_sq_nonneg a.re
  have h2 : 0 ≤ a.im * a.im := int_sq_nonneg a.im
  omega
