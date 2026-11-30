-- Prove2me | Definitions.hex_7c.hex_9d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSmoothRed
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSmoothRed
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:13.815635+00:00
-- url     : https://prove2.me/theorems/7c9d8fb6-20a8-4e52-9d33-b36bc1d8dd36
-- title:
--   PSmooth Red
-- statement:
--   Definitions and structural lemmas for PSmooth Red, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PSmoothRed.lean

import Mathlib
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic
import Definitions.hex_b8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedOfSmoothOverFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct
open UpperTheory.Gal.crystallineComparison


