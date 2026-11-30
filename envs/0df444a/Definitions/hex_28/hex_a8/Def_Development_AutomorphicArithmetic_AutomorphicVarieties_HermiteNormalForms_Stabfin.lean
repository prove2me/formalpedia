-- Prove2me | Definitions.hex_28.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Stabfin
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Stabfin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:12:55.297461+00:00
-- url     : https://prove2.me/theorems/28a8b75b-6b52-580a-b96c-f1255747e7a2
-- title:
--   Stabfin
-- statement:
--   Definitions and structural lemmas for Stabfin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Stabfin.lean

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Definitions.hex_3f.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Locfin
import Definitions.hex_ff.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Spanpsd
import Definitions.hex_81.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Exbasis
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


