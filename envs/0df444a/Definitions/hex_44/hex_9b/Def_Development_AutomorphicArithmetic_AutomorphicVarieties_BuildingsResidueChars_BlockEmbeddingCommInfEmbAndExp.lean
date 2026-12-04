-- Prove2me | Definitions.hex_44.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingCommInfEmbAndExp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingCommInfEmbAndExp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:47.419576+00:00
-- url     : https://prove2.me/theorems/449b88f5-58a8-557d-8fb1-b71412da39cc
-- title:
--   Block Embedding Comm Inf Emb And Exp
-- statement:
--   Definitions and structural lemmas for Block Embedding Comm Inf Emb And Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/BlockEmbeddingCommInfEmbAndExp.lean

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


