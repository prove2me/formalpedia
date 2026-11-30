-- Prove2me | Definitions.hex_d9.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvx
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:51:23.599406+00:00
-- url     : https://prove2.me/theorems/d9941f65-dbe0-4193-98f0-dffda39898be
-- title:
--   Nearvx
-- statement:
--   Definitions and structural lemmas for Nearvx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Nearvx.lean

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_e7.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_FiniteSubfamilySpansDual
import Definitions.hex_6e.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvec
import Definitions.hex_9e.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cardsub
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


