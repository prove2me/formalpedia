-- Prove2me | Definitions.hex_ce.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionWittFrameStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionWittFrameStabilizer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T04:08:11.436027+00:00
-- url     : https://prove2.me/theorems/ce7888a1-c015-54f8-b3c3-d682a4dd10a0
-- title:
--   Levi Decomposition Witt Frame Stabilizer
-- statement:
--   Definitions and structural lemmas for Levi Decomposition Witt Frame Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviDecompositionWittFrameStabilizer.lean

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_d2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFrameStabOfParFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.LeviDecompositionFrame
end GlobalTheory.LeviDecompositionFrame


