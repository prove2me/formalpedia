-- Prove2me | Definitions.hex_d1.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_PoincareDerivativeBound
-- name    : Development_AutomorphicArithmetic_DivisorFrames_PoincareDerivativeBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:26:11.329243+00:00
-- url     : https://prove2.me/theorems/d19d92bb-ab82-5e07-bb95-694cd8ee9028
-- title:
--   Poincare Derivative Bound
-- statement:
--   Definitions and structural lemmas for Poincare Derivative Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PoincareDerivativeBound.lean

import Mathlib
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Definitions.hex_49.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricBoundPuncturedPolydisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexOrder


