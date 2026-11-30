-- Prove2me | Definitions.hex_ad.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrThick
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrThick
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:02:39.614041+00:00
-- url     : https://prove2.me/theorems/ade15bd1-464a-5e3b-b4a0-157d99297b20
-- title:
--   Gr Thick
-- statement:
--   Definitions and structural lemmas for Gr Thick, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ClosureConjugation/GrThick.lean

import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrAlg
import Definitions.hex_23.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ClosureConjugation_GrSs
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


