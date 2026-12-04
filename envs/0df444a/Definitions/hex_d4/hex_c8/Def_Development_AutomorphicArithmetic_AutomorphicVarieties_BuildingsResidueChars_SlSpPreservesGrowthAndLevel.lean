-- Prove2me | Definitions.hex_d4.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SlSpPreservesGrowthAndLevel
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SlSpPreservesGrowthAndLevel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:44:42.758015+00:00
-- url     : https://prove2.me/theorems/d4c84c1d-8147-53b4-93d1-db06d856c4fb
-- title:
--   Sl Sp Preserves Growth And Level
-- statement:
--   Definitions and structural lemmas for Sl Sp Preserves Growth And Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SlSpPreservesGrowthAndLevel.lean

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingFiniteAdelicGLCompatContinuous
import Definitions.hex_44.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeightBlockEmbeddingLe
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


