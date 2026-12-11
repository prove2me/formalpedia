-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.h0_hermitian_zero_diag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:16:31.001756+00:00
-- url     : https://prove2.me/submissions/5f18801d-61ff-4d40-83df-b14feb8ac787

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    (∀ i : Fin 3, H0 i i = GInt.zero) ∧
    (∀ i j : Fin 3, H0 i j = (H0 j i).conj) := by
  decide
