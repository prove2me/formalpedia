-- Prove2me | Definitions.hex_99.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelmerSecondExistsUltrafilterLimit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelmerSecondExistsUltrafilterLimit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:17:05.133141+00:00
-- url     : https://prove2.me/theorems/99c3e0ff-50cf-5f82-a26f-c1958b9084e1
-- title:
--   Selmer Second Exists Ultrafilter Limit
-- statement:
--   Definitions and structural lemmas for Selmer Second Exists Ultrafilter Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SelmerSecondExistsUltrafilterLimit.lean

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_fd.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelmerSecondClosedUnderLimits
import Definitions.hex_e2.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelRed
import Definitions.hex_8f.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_CocFin
import Definitions.hex_5b.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_RhoHom
import Definitions.hex_5e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AmFin
import Definitions.hex_7b.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraFin
import Definitions.hex_65.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SubgroupQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa


