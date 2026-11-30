-- Prove2me | Definitions.hex_69.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoContLev
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoContLev
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:22.426225+00:00
-- url     : https://prove2.me/theorems/6989a476-94ec-5307-bf67-1b3cae7ac45f
-- title:
--   So Cont Lev
-- statement:
--   Definitions and structural lemmas for So Cont Lev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoContLev.lean

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_41.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContTw
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_d8.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X


