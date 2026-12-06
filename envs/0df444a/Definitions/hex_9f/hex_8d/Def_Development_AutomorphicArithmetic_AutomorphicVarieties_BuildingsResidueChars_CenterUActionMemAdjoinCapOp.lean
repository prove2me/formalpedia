-- Prove2me | Definitions.hex_9f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterUActionMemAdjoinCapOp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterUActionMemAdjoinCapOp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:10:00.040533+00:00
-- url     : https://prove2.me/theorems/9f8d6097-9d56-59bd-8ad6-db9ecdfb1bd5
-- title:
--   Center UAction Mem Adjoin Cap Op
-- statement:
--   Definitions and structural lemmas for Center UAction Mem Adjoin Cap Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CenterUActionMemAdjoinCapOp.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9e.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GenGlRelationsAndCommuteOfIsLie
import Definitions.hex_24.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LieMapEqSumIdempotentGen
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


