-- Prove2me | Definitions.hex_fe.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsZFiniteOfCentreSpan
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsZFiniteOfCentreSpan
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:28:16.25082+00:00
-- url     : https://prove2.me/theorems/fe110328-b3f8-50bd-a0c2-77200784f92e
-- title:
--   Is ZFinite Of Centre Span
-- statement:
--   Definitions and structural lemmas for Is ZFinite Of Centre Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IsZFiniteOfCentreSpan.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_b8.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsQdetEqPowAddSumCoeffMemSpan
import Definitions.hex_5c.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIdempotentDecompositionMixedSpace
import Definitions.hex_67.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModBotOfMemAdjoinCommuting
import Definitions.hex_89.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteDimensionalSpanAdjoinOrbitOfCommuting
import Definitions.hex_fb.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QdetGeneratesUniversalEnvelopingCentre
import Definitions.hex_9f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterUActionMemAdjoinCapOp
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


