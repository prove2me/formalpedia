-- Prove2me | Definitions.hex_12.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_CombFloor
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_CombFloor
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:20:12.324808+00:00
-- url     : https://prove2.me/theorems/12e743bc-4bee-47a9-864f-9fae3fdc4a20
-- title:
--   Comb Floor
-- statement:
--   Definitions and structural lemmas for Comb Floor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/CombFloor.lean

import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors


