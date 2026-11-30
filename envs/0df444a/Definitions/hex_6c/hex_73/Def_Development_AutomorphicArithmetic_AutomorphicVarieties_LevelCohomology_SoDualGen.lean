-- Prove2me | Definitions.hex_6c.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDualGen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDualGen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:17:59.411574+00:00
-- url     : https://prove2.me/theorems/6c739196-cdbe-5793-8db2-73e86f6eabf8
-- title:
--   So Dual Gen
-- statement:
--   Definitions and structural lemmas for So Dual Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoDualGen.lean

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_75.hex_8f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_Frobenius
import Definitions.hex_aa.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X


