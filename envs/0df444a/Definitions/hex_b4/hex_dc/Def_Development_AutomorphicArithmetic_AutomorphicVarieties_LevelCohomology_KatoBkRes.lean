-- Prove2me | Definitions.hex_b4.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoBkRes
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoBkRes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:05:42.254627+00:00
-- url     : https://prove2.me/theorems/b4dc4045-5743-54d7-933a-5eeb4f7c525f
-- title:
--   Kato Bk Res
-- statement:
--   Definitions and structural lemmas for Kato Bk Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoBkRes.lean

import Mathlib
import Definitions.hex_ad.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_QuotRepMk
import Definitions.hex_d3.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoResAway
import Definitions.hex_87.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoEmbConj
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato


