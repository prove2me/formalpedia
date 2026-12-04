-- Prove2me | Definitions.hex_50.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocallyFiniteOfAlgModCriterion
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocallyFiniteOfAlgModCriterion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:49.851582+00:00
-- url     : https://prove2.me/theorems/50301d90-025c-5537-a85a-e6bb7bfedeb2
-- title:
--   Locally Finite Of Alg Mod Criterion
-- statement:
--   Definitions and structural lemmas for Locally Finite Of Alg Mod Criterion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LocallyFiniteOfAlgModCriterion.lean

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


