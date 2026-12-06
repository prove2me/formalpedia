-- Prove2me | Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegmentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegmentStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:51:48.231889+00:00
-- url     : https://prove2.me/theorems/61b150d9-1ec3-5491-a402-723524361915
-- title:
--   Step Sum Surjective Initial Segment Statement
-- statement:
--   Definitions and structural lemmas for Step Sum Surjective Initial Segment Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepSumSurjectiveInitialSegmentStatement.lean

import Mathlib
import Definitions.hex_37.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegment
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct


