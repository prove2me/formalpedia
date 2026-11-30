-- Prove2me | Definitions.hex_bc.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_Normkill
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_Normkill
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:33.418005+00:00
-- url     : https://prove2.me/theorems/bc770926-b874-45ba-a9ff-0f713261498f
-- title:
--   Normkill
-- statement:
--   Definitions and structural lemmas for Normkill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/Normkill.lean

import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Mathlib.RingTheory.Ideal.Norm.RelNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V UpperTheory.V.Kum UpperTheory.V.Stick UpperTheory.V.Stk


