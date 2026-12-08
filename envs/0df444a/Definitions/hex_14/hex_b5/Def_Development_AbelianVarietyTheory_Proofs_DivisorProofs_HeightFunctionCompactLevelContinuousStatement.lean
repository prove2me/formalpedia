-- Prove2me | Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFunctionCompactLevelContinuousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFunctionCompactLevelContinuousStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T04:04:26.918952+00:00
-- url     : https://prove2.me/theorems/14b52b7c-8e22-588e-8fdc-171e57ac7e55
-- title:
--   Height Function Compact Level Continuous Statement
-- statement:
--   Definitions and structural lemmas for Height Function Compact Level Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightFunctionCompactLevelContinuousStatement.lean

import Mathlib
import Definitions.hex_08.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFunctionCompactLevelContinuous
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


