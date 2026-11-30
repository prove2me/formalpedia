-- Prove2me | Definitions.hex_ef.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_FlagCharsUnique
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_FlagCharsUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:59:59.934142+00:00
-- url     : https://prove2.me/theorems/efbd66e3-228d-4754-af1c-23ef00177599
-- title:
--   Flag Chars Unique
-- statement:
--   Definitions and structural lemmas for Flag Chars Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/FlagCharsUnique.lean

import Mathlib
import Definitions.hex_43.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SepChars
import Definitions.hex_e3.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct


