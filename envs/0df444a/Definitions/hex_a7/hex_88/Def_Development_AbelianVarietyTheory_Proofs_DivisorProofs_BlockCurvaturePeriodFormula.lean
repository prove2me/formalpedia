-- Prove2me | Definitions.hex_a7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCurvaturePeriodFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCurvaturePeriodFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:17:16.390115+00:00
-- url     : https://prove2.me/theorems/a788c2fe-89a3-52f1-b3d0-58e013389b79
-- title:
--   Block Curvature Period Formula
-- statement:
--   Definitions and structural lemmas for Block Curvature Period Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCurvaturePeriodFormula.lean

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
import Definitions.hex_4a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSumStatement
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZeroStatement
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open scoped ComplexOrder
namespace GlobalTheory.BlockChTwoSum
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
end GlobalTheory.BlockChTwoSum


