-- Prove2me | Definitions.hex_f0.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PNormInt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PNormInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:42.087874+00:00
-- url     : https://prove2.me/theorems/f07cf963-2c87-4eba-9f07-40f532e3a92b
-- title:
--   PNorm Int
-- statement:
--   Definitions and structural lemmas for PNorm Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PNormInt.lean

import Mathlib
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic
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


