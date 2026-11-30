-- Prove2me | Definitions.hex_7e.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Psdcone
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Psdcone
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:54:34.559044+00:00
-- url     : https://prove2.me/theorems/7e30afc9-6a81-403b-8b98-5d05471708c4
-- title:
--   Psdcone
-- statement:
--   Definitions and structural lemmas for Psdcone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Psdcone.lean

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


