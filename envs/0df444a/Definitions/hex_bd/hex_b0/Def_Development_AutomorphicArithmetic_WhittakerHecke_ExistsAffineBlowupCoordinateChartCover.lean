-- Prove2me | Definitions.hex_bd.hex_b0.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsAffineBlowupCoordinateChartCover
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsAffineBlowupCoordinateChartCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:25:55.723211+00:00
-- url     : https://prove2.me/theorems/bdb0641a-6354-4c36-b921-be9a47baa074
-- title:
--   Exists Affine Blowup Coordinate Chart Cover
-- statement:
--   Definitions and structural lemmas for Exists Affine Blowup Coordinate Chart Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsAffineBlowupCoordinateChartCover.lean

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup FunctorialResolution.EmbeddedResolution


