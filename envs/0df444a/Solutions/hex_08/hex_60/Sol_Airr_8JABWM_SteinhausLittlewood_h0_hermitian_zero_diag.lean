-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.h0_hermitian_zero_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:15:13.50213+00:00
-- url     : https://prove2.me/submissions/8ce3e313-a0be-40b6-973b-6f5e32ae0f98

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    (∀ i : Fin 3, H0 i i = GInt.zero) ∧
    (∀ i j : Fin 3, H0 i j = (H0 j i).conj) := by
  refine ⟨by decide, by decide⟩
