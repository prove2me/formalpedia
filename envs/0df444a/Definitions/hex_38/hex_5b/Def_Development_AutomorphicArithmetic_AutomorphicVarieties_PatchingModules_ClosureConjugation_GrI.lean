-- Prove2me | Definitions.hex_38.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrI
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrI
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:07:07.860009+00:00
-- url     : https://prove2.me/theorems/385b9dbb-5870-5a58-a0f8-5f680fd00bf4
-- title:
--   Gr I
-- statement:
--   Definitions and structural lemmas for Gr I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/GrI.lean

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
import Definitions.hex_eb.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UnitsBasic
import Definitions.hex_0c.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UnitsOneBlock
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


