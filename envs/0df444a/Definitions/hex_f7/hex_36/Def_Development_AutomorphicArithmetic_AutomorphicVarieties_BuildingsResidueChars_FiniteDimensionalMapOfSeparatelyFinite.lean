-- Prove2me | Definitions.hex_f7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalMapOfSeparatelyFinite
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalMapOfSeparatelyFinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:16.050535+00:00
-- url     : https://prove2.me/theorems/f736f4fb-f52a-553c-83f4-4510ef9d7228
-- title:
--   Finite Dimensional Map Of Separately Finite
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Map Of Separately Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteDimensionalMapOfSeparatelyFinite.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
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


