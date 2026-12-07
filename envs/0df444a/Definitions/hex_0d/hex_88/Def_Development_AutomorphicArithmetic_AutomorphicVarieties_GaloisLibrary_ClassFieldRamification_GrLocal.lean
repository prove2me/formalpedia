-- Prove2me | Definitions.hex_0d.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_GrLocal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_GrLocal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:24.143345+00:00
-- url     : https://prove2.me/theorems/0d888782-c1bc-5e28-a3e0-0ff52f89bd6c
-- title:
--   Gr Local
-- statement:
--   Definitions and structural lemmas for Gr Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/ClassFieldRamification/GrLocal.lean

import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IsClassFieldHilbert
import Definitions.hex_b6.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_GrMaxOf
import Definitions.hex_97.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_AugKer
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


