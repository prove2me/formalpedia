-- Prove2me | Definitions.hex_29.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UActionMemUnipotentInvariant
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UActionMemUnipotentInvariant
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:45.677657+00:00
-- url     : https://prove2.me/theorems/29fa2049-425f-5894-bb59-78a095edb374
-- title:
--   UAction Mem Unipotent Invariant
-- statement:
--   Definitions and structural lemmas for UAction Mem Unipotent Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/UActionMemUnipotentInvariant.lean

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


