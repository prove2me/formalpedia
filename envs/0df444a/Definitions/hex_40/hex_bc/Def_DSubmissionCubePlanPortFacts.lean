-- Prove2me | Definitions.hex_40.hex_bc.Def_DSubmissionCubePlanPortFacts
-- name    : DSubmissionCubePlanPortFacts
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:05:00.208989+00:00
-- url     : https://prove2.me/theorems/40bcdeb4-f00b-5560-a15d-bcf9511587d3
-- title:
--   D module Submission.Cube.PlanPortFacts
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_1d.hex_14.Def_DSubmissionCubePlanStageParams
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_ab.hex_3e.Def_DSubmissionCubePolicy
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false

/-! # Small cube facts for the ports of the multiscale planner stages

Read-back lemmas of the cube parameter tuple `Cube.PlannerSpec.params` (same slot layout as
`Multiscale.PlanCanParams.params`, so the multiscale names `params_r`, `params_blk`, … are
restated here for the cube tuple), used by the cube ports of the stages A1 (codes),
A2 (keys), C1 (ranks) and D1 (volume tapes). -/

namespace Cube.PlanPortFacts
open OAI.PowerSaving OAI.PowerSaving.RAM
open Cube.Policy (beta L d)
open Cube.PlannerSpec (params blkN rN)

theorem params_blk (k : ℕ) : (params k).2.1.2.2.2.1 = Tape.tab (L k) (blkN k) := rfl
theorem params_r (k : ℕ) : (params k).2.1.2.2.2.2 = Tape.tab (L k) (rN k) := rfl

end Cube.PlanPortFacts


