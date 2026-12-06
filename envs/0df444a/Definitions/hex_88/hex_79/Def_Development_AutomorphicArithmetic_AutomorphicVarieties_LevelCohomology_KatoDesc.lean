-- Prove2me | Definitions.hex_88.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoDesc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoDesc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:05:35.166506+00:00
-- url     : https://prove2.me/theorems/887933b8-c1cf-53b5-9ea7-af13792b77ec
-- title:
--   Kato Desc
-- statement:
--   Definitions and structural lemmas for Kato Desc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoDesc.lean

import Mathlib
import Definitions.hex_ad.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_QuotRepMk
import Definitions.hex_45.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoBkMap
import Definitions.hex_f5.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoFinExt
import Definitions.hex_55.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato


