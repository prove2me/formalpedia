-- Prove2me | Definitions.hex_c4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticUniformLowerBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticUniformLowerBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T17:21:26.04858+00:00
-- url     : https://prove2.me/theorems/c428ef50-72b2-5077-8cfa-a288f889bb06
-- title:
--   Positive Quadratic Uniform Lower Bound
-- statement:
--   Definitions and structural lemmas for Positive Quadratic Uniform Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveQuadraticUniformLowerBound.lean

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff


