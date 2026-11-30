-- Prove2me | Definitions.hex_4a.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearcoord
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearcoord
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:27:34.074117+00:00
-- url     : https://prove2.me/theorems/4a411fb1-9a99-474b-aa52-52c0fba3de16
-- title:
--   Nearcoord
-- statement:
--   Definitions and structural lemmas for Nearcoord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Nearcoord.lean

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_DetPull
import Definitions.hex_b7.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cramer
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Scinv
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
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


