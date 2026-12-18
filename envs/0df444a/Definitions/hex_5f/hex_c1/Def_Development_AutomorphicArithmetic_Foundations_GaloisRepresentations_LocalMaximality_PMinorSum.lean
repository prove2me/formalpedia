-- Prove2me | Definitions.hex_5f.hex_c1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PMinorSum
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PMinorSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:52:59.657952+00:00
-- url     : https://prove2.me/theorems/5fc16bc1-9e75-5fa8-9187-b9ad3993bbab
-- title:
--   PMinor Sum
-- statement:
--   Definitions and structural lemmas for PMinor Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PMinorSum.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct


