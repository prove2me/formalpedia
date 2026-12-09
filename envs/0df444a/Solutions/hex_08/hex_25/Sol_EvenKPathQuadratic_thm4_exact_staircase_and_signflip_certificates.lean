-- Prove2me | solution 1 for EvenKPathQuadratic.thm4_exact_staircase_and_signflip_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:25:30.723027+00:00
-- url     : https://prove2.me/submissions/195a7074-79fe-4f17-b8b3-1209070be9b3

import Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S

open EvenKPathQuadratic

theorem solution :
    checkStaircase 2 1 = true ∧
    checkStaircase 2 2 = true ∧
    checkStaircase 4 1 = true ∧
    checkStaircase 4 2 = true ∧
    checkStaircase 6 1 = true ∧
    checkSignFlip 2 = true ∧
    checkSignFlip 4 = true ∧
    checkSignFlip 6 = true := by
  decide
