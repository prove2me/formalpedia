-- Prove2me | solution 1 for Scott1980.Neighborhood.iPlus_isComputableMap
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:38:59.309559+00:00
-- url     : https://prove2.me/submissions/c3edf724-bf48-406e-93e0-51e0d90bd569

import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326

theorem solution : IsComputableMap sumUUPresentation UComputablePresentation iPlus := by
  exact (theorem_8_8_b_strong sumUUPresentation).choose_spec.choose_spec.2.2.1
