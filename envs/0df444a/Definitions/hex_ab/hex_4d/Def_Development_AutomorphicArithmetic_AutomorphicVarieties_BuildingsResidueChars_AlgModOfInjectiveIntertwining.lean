-- Prove2me | Definitions.hex_ab.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModOfInjectiveIntertwining
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModOfInjectiveIntertwining
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:19:19.619492+00:00
-- url     : https://prove2.me/theorems/ab4d88f8-7c00-57bf-b040-e31486779d25
-- title:
--   Alg Mod Of Injective Intertwining
-- statement:
--   Definitions and structural lemmas for Alg Mod Of Injective Intertwining, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/AlgModOfInjectiveIntertwining.lean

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


