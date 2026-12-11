-- Prove2me | solution 1 for NonAbelianADERicciChasms.complete_bipartite_cyclic_shift_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:49:05.798274+00:00
-- url     : https://prove2.me/submissions/7725e254-6015-43b4-ad2b-83831184cba9

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (pi pj pir pjr : Int) :
    (pj - pir) + (pjr - pi) = (pj - pi) + (pjr - pir) := by
  omega
