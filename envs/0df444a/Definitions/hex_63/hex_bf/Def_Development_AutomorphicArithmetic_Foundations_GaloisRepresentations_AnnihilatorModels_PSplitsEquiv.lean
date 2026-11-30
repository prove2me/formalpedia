-- Prove2me | Definitions.hex_63.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSplitsEquiv
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSplitsEquiv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:00.093246+00:00
-- url     : https://prove2.me/theorems/63bfa7dd-9ae9-4037-80bf-88bf8f2a1c0e
-- title:
--   PSplits Equiv
-- statement:
--   Definitions and structural lemmas for PSplits Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PSplitsEquiv.lean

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


