-- Prove2me | solution 2 for Scott1982.InfoSys.vPairRFinset_empty
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:01:49.942979+00:00
-- url     : https://prove2.me/submissions/6cc179a1-0ba0-4ab8-a05c-485d4481eed2

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem solution : vPairRFinset (∅ : Finset VToken) = ∅ := rfl
