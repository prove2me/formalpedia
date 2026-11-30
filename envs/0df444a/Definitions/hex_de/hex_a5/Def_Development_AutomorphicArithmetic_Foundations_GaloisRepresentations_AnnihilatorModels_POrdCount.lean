-- Prove2me | Definitions.hex_de.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_POrdCount
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_POrdCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:54.060803+00:00
-- url     : https://prove2.me/theorems/dea56efa-981b-5e39-a509-955a0c8cdafc
-- title:
--   POrd Count
-- statement:
--   Definitions and structural lemmas for POrd Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/POrdCount.lean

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


