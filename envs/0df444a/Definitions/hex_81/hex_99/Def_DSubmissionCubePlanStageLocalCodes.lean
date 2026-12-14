-- Prove2me | Definitions.hex_81.hex_99.Def_DSubmissionCubePlanStageLocalCodes
-- name    : DSubmissionCubePlanStageLocalCodes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:46:30.222927+00:00
-- url     : https://prove2.me/theorems/81996e6e-4794-51ea-b6ae-4b7c57eb6599
-- title:
--   D module Submission.Cube.PlanStageLocalCodes
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_46.hex_97.Def_DSubmissionMultiscalePlanStageLocalCodes
import Definitions.hex_04.hex_f1.Def_DSubmissionCubePlanStageTrees
import Definitions.hex_7e.hex_67.Def_DSubmissionCubePlanStageLocalCodesDry
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_ed.hex_9d.Def_DSubmissionMultiscalePlanStageLocalCodesMath
import Definitions.hex_de.hex_d8.Def_DSubmissionMultiscalePlanStageTreesDry
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false

/-! # Work item D2, closed: the local-label numerics and the trees stage

`localCodes` is the `LocalCodes` interface of `PlanStageTreesDry` (red source codes `srcCN`,
destination test `dstWN`, packed local index `pkWN` of `PlanStageLocalCodesMath`, with the
`Dry` derivations of `PlanStageLocalCodesDry`), and `stage_trees` is
`PlannerSpec.stage_trees` without hypotheses.

Cube port of `Multiscale/PlanStageLocalCodes.lean` (credit to its authors). Only the declarations
that read the width plan are copied, with
`Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}` replaced by the cube modules (cube
read-backs of the parameter tuple in `Cube/PlanPortFacts3.lean`); cube names in
`Cube.PlanStageTrees` shadow the multiscale ones. -/

namespace Cube.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM Cube.PlannerSpec
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol
  TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
open Multiscale.PlanStageTrees

/-- The local-label numerics of the free rectangles. -/
noncomputable def localCodes : LocalCodes where
  srcC := srcCN
  dstW := dstWN
  pkW := pkWN
  src_spec := fun k e l he hl => src_spec' k e l he hl
  dst_spec := fun k j v hj => dst_spec' k j v hj
  pk_spec := fun k j v hj _ => pk_spec' k j v hj
  src_dry := by intro κ c π hc e l he hl _ _; exact src_dryL hc he hl
  dst_dry := by intro κ c π hc j u hj hu _ _; exact dst_dryL hc hj hu
  pk_dry := by intro κ c π hc j u hj hu _ _; exact pk_dryL hc hj hu

/-- **D2** (`PlannerSpec.stage_trees`). -/
theorem stage_trees : b3.Dry small TTrees trees := stage_trees' localCodes

end Cube.PlanStageTrees


