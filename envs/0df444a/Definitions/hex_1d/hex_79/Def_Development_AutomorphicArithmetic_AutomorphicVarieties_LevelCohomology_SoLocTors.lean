-- Prove2me | Definitions.hex_1d.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocTors
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocTors
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:09:08.681864+00:00
-- url     : https://prove2.me/theorems/1d792064-d643-5a01-872e-aae146a2518d
-- title:
--   So Loc Tors
-- statement:
--   Definitions and structural lemmas for So Loc Tors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoLocTors.lean

import Definitions.hex_05.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocKill
import Definitions.hex_18.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDecNe
import Definitions.hex_85.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCobLim
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X


