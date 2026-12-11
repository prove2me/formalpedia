-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.f4_basis_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:15:23.673702+00:00
-- url     : https://prove2.me/submissions/f97b8b09-31fb-448d-80e1-c5bafad4cbc7

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    let v1 := [1, 1, 1, -1]
    let v2 := [1, -1, 1, 1]
    let v3 := [1, 1, -1, 1]
    let v4 := [1, -1, -1, -1]
    (dot4 v1 v1 = 4 ∧ dot4 v2 v2 = 4 ∧ dot4 v3 v3 = 4 ∧ dot4 v4 v4 = 4) ∧
    (dot4 v1 v2 = 0 ∧ dot4 v1 v3 = 0 ∧ dot4 v1 v4 = 0 ∧
     dot4 v2 v3 = 0 ∧ dot4 v2 v4 = 0 ∧ dot4 v3 v4 = 0) := by
  decide
