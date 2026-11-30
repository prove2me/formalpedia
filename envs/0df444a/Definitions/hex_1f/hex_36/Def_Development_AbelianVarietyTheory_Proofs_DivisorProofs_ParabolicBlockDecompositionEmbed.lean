-- Prove2me | Definitions.hex_1f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicBlockDecompositionEmbed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicBlockDecompositionEmbed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:19:10.831425+00:00
-- url     : https://prove2.me/theorems/1f36e73f-4901-5d0e-9c38-c551964d7986
-- title:
--   Parabolic Block Decomposition Embed
-- statement:
--   Definitions and structural lemmas for Parabolic Block Decomposition Embed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicBlockDecompositionEmbed.lean

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Definitions.hex_61.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonalStatement
import Definitions.hex_94.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivialStatement
import Definitions.hex_73.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockConjUnipotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
namespace GlobalTheory.GamMul.BlockId
end GlobalTheory.GamMul.BlockId


