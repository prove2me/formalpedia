-- Prove2me | Definitions.hex_4d.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ImportsAlt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ImportsAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:32.053833+00:00
-- url     : https://prove2.me/theorems/4d1a23f5-2386-5f69-9d0b-e08fb721d8c0
-- title:
--   Imports Alt
-- statement:
--   Definitions and structural lemmas for Imports Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/StickelbergerTheorem/ImportsAlt.lean

import Definitions.hex_7e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_CarryAll
import Definitions.hex_12.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_CombFloor
import Definitions.hex_40.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ZpowSumEqProd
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


