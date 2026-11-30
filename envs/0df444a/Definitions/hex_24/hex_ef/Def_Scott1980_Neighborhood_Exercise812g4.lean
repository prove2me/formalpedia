-- Prove2me | Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
-- name    : Scott1980_Neighborhood_Exercise812g4
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:30:23.893212+00:00
-- url     : https://prove2.me/theorems/24ef277a-40ea-50db-802d-e21e69387d03
-- title:
--   Exercise812g4
-- statement:
--   Definitions and structural lemmas for Exercise812g4, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812g4.lean

import Definitions.hex_2c.hex_c1.Def_Scott1980_Neighborhood_Exercise812eD
import Definitions.hex_15.hex_bf.Def_Scott1980_Neighborhood_Exercise812f
import Definitions.hex_f4.hex_43.Def_Scott1980_Neighborhood_Exercise812g1a
import Definitions.hex_e3.hex_8a.Def_Scott1980_Neighborhood_Exercise812g1b
import Definitions.hex_db.hex_9c.Def_Scott1980_Neighborhood_Exercise812g2
import Theorems.hex_84.hex_53.Thm_Scott1980_Neighborhood_UX_zero
import Theorems.hex_99.hex_09.Thm_Scott1980_Neighborhood_U_diffClosed
import Theorems.hex_eb.hex_87.Thm_Scott1980_Neighborhood_U_isPositive
import Theorems.hex_d5.hex_b7.Thm_Scott1980_Neighborhood_U_master_nonempty
import Theorems.hex_1c.hex_f7.Thm_Scott1980_Neighborhood_U_noMinimal
import Theorems.hex_53.hex_ef.Thm_Scott1980_Neighborhood_VX_zero
import Theorems.hex_eb.hex_16.Thm_Scott1980_Neighborhood_V_diffClosed
import Theorems.hex_99.hex_30.Thm_Scott1980_Neighborhood_V_isPositive
import Theorems.hex_a7.hex_49.Thm_Scott1980_Neighborhood_V_master_nonempty
import Theorems.hex_64.hex_68.Thm_Scott1980_Neighborhood_V_noMinimal
import Theorems.hex_f9.hex_1d.Thm_Scott1980_Neighborhood_hxSplit812e
import Theorems.hex_fc.hex_4d.Thm_Scott1980_Neighborhood_hySplit812f

set_option autoImplicit true
namespace Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem Exercise718
noncomputable def effectiveIso812_UV : EffectiveIso UComputablePresentation VComputablePresentation :=
  effectiveIso812d UComputablePresentation VComputablePresentation U_isComputableDiff
    V_isComputableDiff splitX812e isComputableSplit_812e splitX812f isComputableSplit_812f
    U_isPositive U_diffClosed U_noMinimal hxSplit812e V_isPositive V_diffClosed V_noMinimal
    hySplit812f U_master_nonempty V_master_nonempty U_isComputableUnion V_isComputableUnion UX_zero
    VX_zero
end Scott1980.Neighborhood


