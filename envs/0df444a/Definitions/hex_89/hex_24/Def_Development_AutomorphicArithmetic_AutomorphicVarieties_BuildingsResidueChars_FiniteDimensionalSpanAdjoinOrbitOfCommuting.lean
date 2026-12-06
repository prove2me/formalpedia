-- Prove2me | Definitions.hex_89.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalSpanAdjoinOrbitOfCommuting
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalSpanAdjoinOrbitOfCommuting
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:26:23.773871+00:00
-- url     : https://prove2.me/theorems/89240f2b-7faa-5718-b39e-8723a5ff478e
-- title:
--   Finite Dimensional Span Adjoin Orbit Of Commuting
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Span Adjoin Orbit Of Commuting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteDimensionalSpanAdjoinOrbitOfCommuting.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_79.hex_30.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalSpanAdjoinApplyOfCommutingAlgeb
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


