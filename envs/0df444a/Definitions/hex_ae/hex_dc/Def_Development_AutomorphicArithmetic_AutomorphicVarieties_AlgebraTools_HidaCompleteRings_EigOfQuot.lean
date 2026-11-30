-- Prove2me | Definitions.hex_ae.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_EigOfQuot
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_EigOfQuot
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:04.798855+00:00
-- url     : https://prove2.me/theorems/aedca285-a0b8-411b-b3a9-618732abab06
-- title:
--   Eig Of Quot
-- statement:
--   Definitions and structural lemmas for Eig Of Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/EigOfQuot.lean

import Mathlib
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct


