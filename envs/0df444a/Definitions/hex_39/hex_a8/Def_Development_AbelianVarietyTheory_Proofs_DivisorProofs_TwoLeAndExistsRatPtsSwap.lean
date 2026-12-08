-- Prove2me | Definitions.hex_39.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeAndExistsRatPtsSwap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeAndExistsRatPtsSwap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T03:14:56.501866+00:00
-- url     : https://prove2.me/theorems/39a8a9c4-4127-54f3-850c-d66d5b5b5f54
-- title:
--   Two Le And Exists Rat Pts Swap
-- statement:
--   Definitions and structural lemmas for Two Le And Exists Rat Pts Swap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLeAndExistsRatPtsSwap.lean

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.StdPar GlobalTheory.ResLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ResLine.Swap
section Swap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Swap
end GlobalTheory.ResLine.Swap
end


