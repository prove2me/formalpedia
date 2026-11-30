-- Prove2me | Definitions.hex_df.hex_c5.Def_BKAR_OrderedAssembly
-- name    : BKAR_OrderedAssembly
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T10:09:46.591809+00:00
-- url     : https://prove2.me/theorems/dfc51cbd-c631-4d8f-a45c-6cea571a79e5
-- title:
--   Ordered Assembly
-- statement:
--   Definitions and structural lemmas for Ordered Assembly, from Scott Armstrong (scottnarmstrong/BKARForestFormula; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned BKAR forest interpolation formula development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/OrderedAssembly.lean

import Definitions.hex_25.hex_65.Def_BKAR_OrderedAssembly_LocalRecursion
import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
import Definitions.hex_20.hex_d4.Def_BKAR_OrderedAssembly_AllBranchesRegrouping
import Definitions.hex_19.hex_4d.Def_BKAR_OrderedAssembly_AllBranchesTelescoping
import Definitions.hex_70.hex_da.Def_BKAR_OrderedAssembly_AllBranchesFibers
import Definitions.hex_73.hex_1a.Def_BKAR_OrderedAssembly_AllBranchesFiberBridge
import Definitions.hex_30.hex_83.Def_BKAR_OrderedAssembly_CanonicalForestBridge
import Definitions.hex_3d.hex_63.Def_BKAR_OrderedAssembly_ChosenGrowth
import Definitions.hex_be.hex_15.Def_BKAR_OrderedAssembly_CanonicalSector
import Definitions.hex_54.hex_99.Def_BKAR_OrderedAssembly_CubeFold
import Definitions.hex_c6.hex_ea.Def_BKAR_OrderedAssembly_ForestIndexCube
import Definitions.hex_56.hex_f8.Def_BKAR_OrderedAssembly_AllBranchesFiberSmoothness
import Definitions.hex_c2.hex_93.Def_BKAR_OrderedAssembly_AllBranchesSmoothness
set_option autoImplicit false


