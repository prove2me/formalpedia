-- Prove2me | Definitions.hex_42.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_RingBc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_RingBc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:47:02.51425+00:00
-- url     : https://prove2.me/theorems/4235fb74-2366-5833-a54c-448e8220f0d1
-- title:
--   Ring Bc
-- statement:
--   Definitions and structural lemmas for Ring Bc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/RingBc.lean

import Definitions.hex_93.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_SinfRel
import Definitions.hex_6c.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_TilCo
import Definitions.hex_21.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_ResidBc
import Definitions.hex_60.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_PairBc
import Definitions.hex_0c.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_FreeBc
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


