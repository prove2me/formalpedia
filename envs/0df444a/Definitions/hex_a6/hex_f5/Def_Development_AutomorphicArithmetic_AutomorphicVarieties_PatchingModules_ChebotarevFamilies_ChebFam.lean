-- Prove2me | Definitions.hex_a6.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_ChebFam
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_ChebFam
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T23:11:00.036481+00:00
-- url     : https://prove2.me/theorems/a6f53bc5-a745-5323-8f0b-6f7c6e03551e
-- title:
--   Cheb Fam
-- statement:
--   Definitions and structural lemmas for Cheb Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/ChebFam.lean

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_1a.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_ChebOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa


