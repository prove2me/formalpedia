-- Prove2me | Definitions.hex_59.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_ExistsUltraLimitPairOfEventualQuotientMaps
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_ExistsUltraLimitPairOfEventualQuotientMaps
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:01.846495+00:00
-- url     : https://prove2.me/theorems/590ec0bd-53c0-5011-ba1e-2b4cc97cd2fa
-- title:
--   Exists Ultra Limit Pair Of Eventual Quotient Maps
-- statement:
--   Definitions and structural lemmas for Exists Ultra Limit Pair Of Eventual Quotient Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/ExistsUltraLimitPairOfEventualQuotientMaps.lean

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_50.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_KjMap
import Definitions.hex_12.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_UlimQuot
import Definitions.hex_41.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_Imports
import Definitions.hex_8f.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ULimConst
import Definitions.hex_4a.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_FinCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct


