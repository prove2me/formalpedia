-- Prove2me | Definitions.hex_3f.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Coordinates
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Coordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:49:12.181777+00:00
-- url     : https://prove2.me/theorems/3f0a20cd-aaab-5e34-9329-c3d52dce117e
-- title:
--   Coordinates
-- statement:
--   Definitions and structural lemmas for Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Coordinates.lean

import Mathlib
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_DatumToG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField TensorProduct Matrix Pointwise NumberField Topology ContDiff NNReal ENNReal Polynomial DirectSum BigOperators InnerProductSpace Manifold


