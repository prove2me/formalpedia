-- Prove2me | Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:04:16.437504+00:00
-- url     : https://prove2.me/theorems/2b5c1cc5-1c4c-4615-a5c8-ace107bfc86c
-- title:
--   Rypos
-- statement:
--   Definitions and structural lemmas for Rypos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Rypos.lean

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2d.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Grampd
import Definitions.hex_49.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_RealVec
import Definitions.hex_5d.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Realsurj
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


