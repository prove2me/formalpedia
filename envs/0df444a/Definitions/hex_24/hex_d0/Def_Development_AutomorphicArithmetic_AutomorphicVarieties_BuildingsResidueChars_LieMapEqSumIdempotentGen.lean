-- Prove2me | Definitions.hex_24.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LieMapEqSumIdempotentGen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LieMapEqSumIdempotentGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:20.978628+00:00
-- url     : https://prove2.me/theorems/24d04eeb-65d7-51a8-9022-a21859580bb7
-- title:
--   Lie Map Eq Sum Idempotent Gen
-- statement:
--   Definitions and structural lemmas for Lie Map Eq Sum Idempotent Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LieMapEqSumIdempotentGen.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing


