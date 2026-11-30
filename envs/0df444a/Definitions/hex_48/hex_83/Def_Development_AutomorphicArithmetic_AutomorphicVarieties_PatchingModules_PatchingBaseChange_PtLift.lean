-- Prove2me | Definitions.hex_48.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_PtLift
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_PtLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:57.608797+00:00
-- url     : https://prove2.me/theorems/4883f8ac-e142-4f7a-a1ea-3919b39afae6
-- title:
--   Pt Lift
-- statement:
--   Definitions and structural lemmas for Pt Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/PtLift.lean

import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
import Definitions.hex_1b.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_PsEv
import Definitions.hex_b9.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaOverLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct


