-- Prove2me | Definitions.hex_5e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivReps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivReps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T17:32:05.254309+00:00
-- url     : https://prove2.me/theorems/5e5f70bf-c8d1-52c3-9ec3-df48a680f5f2
-- title:
--   Exists Equiv Reps
-- statement:
--   Definitions and structural lemmas for Exists Equiv Reps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivReps.lean

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_22.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFunctionScalingParabolicStatement
import Definitions.hex_4c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalBisStatement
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
namespace GlobalTheory.ResLine
end GlobalTheory.ResLine


