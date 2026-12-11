-- Prove2me | solution 1 for HodgeBraessCore.cotorsion_leading_constants_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:58:28.143625+00:00
-- url     : https://prove2.me/submissions/66146a87-ce28-483a-b34c-16957651613f

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution :
    let f := fun q : Int => ((q * q - 1) * (q * q - 1), q * q * q * q)
    f 2 = (9, 16) ∧ f 3 = (64, 81) ∧ f 4 = (225, 256) := by
  decide
