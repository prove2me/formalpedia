-- Prove2me | Definitions.hex_94.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnfone
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnfone
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:59:32.879053+00:00
-- url     : https://prove2.me/theorems/943b3e4f-5708-48d4-bb82-7576b0b69eec
-- title:
--   Hnfone
-- statement:
--   Definitions and structural lemmas for Hnfone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Hnfone.lean

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Scinv
import Definitions.hex_a2.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnfeq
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


