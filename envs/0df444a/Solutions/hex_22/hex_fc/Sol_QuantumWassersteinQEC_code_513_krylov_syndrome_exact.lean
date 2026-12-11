-- Prove2me | solution 1 for QuantumWassersteinQEC.code_513_krylov_syndrome_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:50:13.854348+00:00
-- url     : https://prove2.me/submissions/4f73c922-f5ac-4f1c-9ca4-d2dae5014555

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    let num1 := (32 - 1) + (32 - 16) + (32 - 31)
    let num2 := 0 * 1 + 1 * 15 + 2 * 15 + 3 * 1
    num1 = 48 ∧ num2 = 48 ∧ 2 * num1 = 3 * 32 := by
  decide
