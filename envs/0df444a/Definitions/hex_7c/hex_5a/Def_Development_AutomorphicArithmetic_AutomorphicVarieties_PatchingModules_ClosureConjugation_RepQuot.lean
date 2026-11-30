-- Prove2me | Definitions.hex_7c.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_RepQuot
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_RepQuot
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:19:05.775029+00:00
-- url     : https://prove2.me/theorems/7c5ae023-47fa-59a2-9c09-635b68681380
-- title:
--   Rep Quot
-- statement:
--   Definitions and structural lemmas for Rep Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/RepQuot.lean

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_FSurj
import Definitions.hex_32.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_RepGens
import Definitions.hex_1a.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_LiftEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.CA UpperTheory.V.Pa Polynomial
open scoped TensorProduct


