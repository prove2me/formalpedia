-- Prove2me | Definitions.hex_a0.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_ChainLift
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_ChainLift
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:19:36.101715+00:00
-- url     : https://prove2.me/theorems/a0bbb39c-c8d2-43ab-981f-2e016c1de26d
-- title:
--   Chain Lift
-- statement:
--   Definitions and structural lemmas for Chain Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/ChainLift.lean

import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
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


