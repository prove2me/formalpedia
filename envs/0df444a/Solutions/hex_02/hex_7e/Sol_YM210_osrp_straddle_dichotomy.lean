-- Prove2me | solution 1 for YM210.osrp_straddle_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:33:25.915425+00:00
-- url     : https://prove2.me/submissions/025cb839-10ae-46b5-a5da-da904e7d1ef1

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem solution :
    straddles false false = false ∧
    straddles true false = false ∧
    straddles false true = false ∧
    straddles true true = true :=
  ⟨rfl, rfl, rfl, rfl⟩
