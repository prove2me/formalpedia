-- Prove2me | Definitions.hex_c9.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDirVal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDirVal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:57:10.400864+00:00
-- url     : https://prove2.me/theorems/c99c5a9c-6685-51c1-8b81-09968975275b
-- title:
--   Hc Dir Val
-- statement:
--   Definitions and structural lemmas for Hc Dir Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcDirVal.lean

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.X


