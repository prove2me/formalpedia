-- Prove2me | Definitions.hex_b7.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_ArPl
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_ArPl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:17.06248+00:00
-- url     : https://prove2.me/theorems/b7f422d2-7bc8-5734-8a91-25a543020430
-- title:
--   Ar Pl
-- statement:
--   Definitions and structural lemmas for Ar Pl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AutomorphicDetection/ArPl.lean

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_7d.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_PhiGS
import Definitions.hex_61.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_PhiDec
import Definitions.hex_a3.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_FrSNormal
import Definitions.hex_7f.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_HomBound
import Definitions.hex_17.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_LevUp
import Definitions.hex_fa.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_StarSingle
import Definitions.hex_a6.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_ChebFam
import Definitions.hex_81.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_PLNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa


