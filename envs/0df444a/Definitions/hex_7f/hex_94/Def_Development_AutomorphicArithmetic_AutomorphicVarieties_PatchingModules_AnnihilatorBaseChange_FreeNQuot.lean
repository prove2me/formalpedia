-- Prove2me | Definitions.hex_7f.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_FreeNQuot
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_FreeNQuot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:25:55.57071+00:00
-- url     : https://prove2.me/theorems/7f9450bb-15c0-47f8-aef8-e4a83d7736de
-- title:
--   Free NQuot
-- statement:
--   Definitions and structural lemmas for Free NQuot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/FreeNQuot.lean

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_e7.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_OneAddPowSubOneMem
import Definitions.hex_8b.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FreeModuleQuotient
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


