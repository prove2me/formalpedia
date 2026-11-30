-- Prove2me | Definitions.hex_97.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeBoundByPartials
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeBoundByPartials
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T19:17:44.559798+00:00
-- url     : https://prove2.me/theorems/97129be8-3dbb-4df9-be2d-829e1fcaef50
-- title:
--   Iterated Derivative Bound By Partials
-- statement:
--   Definitions and structural lemmas for Iterated Derivative Bound By Partials, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeBoundByPartials.lean

import Mathlib
import Definitions.hex_38.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTemperateGrowthElim
import Definitions.hex_04.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClmSupBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SliceSchwartz GlobalTheory.SliceOp
open scoped ContDiff


