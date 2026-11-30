-- Prove2me | Definitions.hex_70.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ArtinRees
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ArtinRees
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:17:49.268056+00:00
-- url     : https://prove2.me/theorems/7003513a-f2bb-56f8-bece-e9c6cf82aad5
-- title:
--   Artin Rees
-- statement:
--   Definitions and structural lemmas for Artin Rees, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ArtinRees.lean

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_0f.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_IsInternalCongr
import Definitions.hex_e5.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MemPowSmulLe
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Mathlib.RingTheory.Filtration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr


