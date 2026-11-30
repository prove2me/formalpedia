-- Prove2me | Definitions.hex_15.hex_bf.Def_Scott1980_Neighborhood_Exercise812f
-- name    : Scott1980_Neighborhood_Exercise812f
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:15:20.48097+00:00
-- url     : https://prove2.me/theorems/15bf0b59-9e81-5644-8028-defebfd91ad5
-- title:
--   Exercise812f
-- statement:
--   Definitions and structural lemmas for Exercise812f, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812f.lean

import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_b6.hex_d1.Def_Scott1980_Neighborhood_UBisection2
import Definitions.hex_ea.hex_07.Def_Scott1980_Neighborhood_VDiff
import Theorems.hex_1c.hex_f7.Thm_Scott1980_Neighborhood_U_noMinimal
import Theorems.hex_eb.hex_16.Thm_Scott1980_Neighborhood_V_diffClosed
import Theorems.hex_99.hex_30.Thm_Scott1980_Neighborhood_V_isPositive
import Theorems.hex_64.hex_68.Thm_Scott1980_Neighborhood_V_noMinimal

set_option autoImplicit true
namespace Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
noncomputable def splitX812f : Set ℕ → Set ℚ → Set ℕ → Set ℚ × Set ℚ :=
  ComputableBisection.splitFromBisection VComputablePresentation V_isComputableDiff UBisection2
    U_noMinimal
noncomputable def isComputableSplit_812f :
    IsComputableSplit VComputablePresentation UComputablePresentation splitX812f :=
  ComputableBisection.isComputableSplit_ofBisection VComputablePresentation V_isComputableDiff
    UBisection2 U_noMinimal V_isPositive V_noMinimal V_diffClosed
end Scott1980.Neighborhood


