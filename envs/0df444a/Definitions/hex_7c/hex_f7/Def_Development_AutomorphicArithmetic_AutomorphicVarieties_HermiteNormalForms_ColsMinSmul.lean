-- Prove2me | Definitions.hex_7c.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ColsMinSmul
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ColsMinSmul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:01:40.76792+00:00
-- url     : https://prove2.me/theorems/7cf7791d-4de2-5d37-a5be-6203bacbaba6
-- title:
--   Cols Min Smul
-- statement:
--   Definitions and structural lemmas for Cols Min Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/ColsMinSmul.lean

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_60.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Imports
import Definitions.hex_ff.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Spanpsd
import Definitions.hex_81.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Exbasis
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_DetPull
import Definitions.hex_e5.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnf
import Definitions.hex_d9.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvx
import Definitions.hex_8f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_SimpSpan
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


