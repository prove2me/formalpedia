-- Prove2me | solution 1 for MobiusLadderKPowerCore.thm3_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:28:29.019303+00:00
-- url     : https://prove2.me/submissions/bff88253-123f-4e98-a980-b8aa0b0e4064

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution :
    pellLucas 10 = 3363 ∧
    Nat.gcd 3363 219 = 3 ∧
    pellLucas 12 = 19601 ∧
    Nat.gcd 19601 311 = 1 ∧
    (2 ^ (2 * 9 - 3 - 1) * ((2 * 9 - 1) + 2 * 2 * (9 - 1 - 2 * 2)) * (9 / 3) ^ (3 - 1) : Nat)
      = 4866048 ∧
    (2 ^ (2 * 21 - 3 - 1) * ((2 * 21 - 1) + 2 * 2 * (21 - 1 - 2 * 5)) * (21 / 3) ^ (3 - 1) : Nat)
      = 1090990412660736 := by
  decide
