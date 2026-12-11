-- Prove2me | solution 1 for NonAbelianADERicciChasms.ade_cyclic_a5_a9_dephasing_chasms
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:47:13.415991+00:00
-- url     : https://prove2.me/submissions/d28b61a6-cc38-414d-a36f-9e7b4ab9309b

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution :
    ((2 : Int) * 3 > 5) ∧ ((3 : Int) * 3 > 5) := by
  omega
