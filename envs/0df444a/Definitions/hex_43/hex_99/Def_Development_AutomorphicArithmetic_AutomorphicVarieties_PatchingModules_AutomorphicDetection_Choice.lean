-- Prove2me | Definitions.hex_43.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_Choice
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_Choice
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:04:35.276386+00:00
-- url     : https://prove2.me/theorems/439968b4-abdb-56a1-8aa0-a1c28bb13aeb
-- title:
--   Choice
-- statement:
--   Definitions and structural lemmas for Choice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AutomorphicDetection/Choice.lean

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_c8.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_Detection
import Definitions.hex_61.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_CharPOfPadic
import Definitions.hex_76.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_OmDense
import Definitions.hex_4e.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DetFin
import Definitions.hex_17.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_CharPOfPadicAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa


