-- Prove2me | Definitions.hex_ab.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PDinvExact
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PDinvExact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:24:40.986508+00:00
-- url     : https://prove2.me/theorems/ab2c1ead-2bf1-46d0-b65d-8783075e2b0e
-- title:
--   PDinv Exact
-- statement:
--   Definitions and structural lemmas for PDinv Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PDinvExact.lean

import Mathlib
import Definitions.hex_e0.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_DinvExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open UpperTheory.Gal.crystallineComparison


