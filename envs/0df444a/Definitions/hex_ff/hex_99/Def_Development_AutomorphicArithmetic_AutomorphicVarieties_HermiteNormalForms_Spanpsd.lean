-- Prove2me | Definitions.hex_ff.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Spanpsd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Spanpsd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:52:04.022366+00:00
-- url     : https://prove2.me/theorems/ff99ea47-d43b-5f21-9793-338fa36f9913
-- title:
--   Spanpsd
-- statement:
--   Definitions and structural lemmas for Spanpsd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Spanpsd.lean

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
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


