-- Prove2me | Definitions.hex_e2.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_MinkGen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_MinkGen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:00.793303+00:00
-- url     : https://prove2.me/theorems/e24244a2-7333-5bcb-a7ef-f6e277e5c2e5
-- title:
--   Mink Gen
-- statement:
--   Definitions and structural lemmas for Mink Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/ClassFieldRamification/MinkGen.lean

import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IsClassFieldHilbert
import Definitions.hex_47.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IneFixQ
import Definitions.hex_bd.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_MinkRam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField UpperTheory.V.Kum UpperTheory.V.CF
open scoped Pointwise


