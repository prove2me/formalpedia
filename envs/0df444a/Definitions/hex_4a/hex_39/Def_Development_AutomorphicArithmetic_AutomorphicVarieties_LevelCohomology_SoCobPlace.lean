-- Prove2me | Definitions.hex_4a.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCobPlace
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCobPlace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:29:42.714155+00:00
-- url     : https://prove2.me/theorems/4a39b72c-9923-5239-b2a1-01517f94533e
-- title:
--   So Cob Place
-- statement:
--   Definitions and structural lemmas for So Cob Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoCobPlace.lean

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X
open scoped Pointwise


