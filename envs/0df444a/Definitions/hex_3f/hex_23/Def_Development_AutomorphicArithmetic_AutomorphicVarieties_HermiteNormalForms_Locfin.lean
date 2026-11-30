-- Prove2me | Definitions.hex_3f.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Locfin
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Locfin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:01:45.038431+00:00
-- url     : https://prove2.me/theorems/3f238ff0-266e-46d9-812f-1801e54acccf
-- title:
--   Locfin
-- statement:
--   Definitions and structural lemmas for Locfin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Locfin.lean

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_e9.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_LowbdSmul
import Definitions.hex_e2.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cntconj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder


