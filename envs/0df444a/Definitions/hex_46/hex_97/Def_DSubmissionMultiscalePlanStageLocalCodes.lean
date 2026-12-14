-- Prove2me | Definitions.hex_46.hex_97.Def_DSubmissionMultiscalePlanStageLocalCodes
-- name    : DSubmissionMultiscalePlanStageLocalCodes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:35:21.616973+00:00
-- url     : https://prove2.me/theorems/4697b218-6c05-50b1-87d9-9e01c2a6d239
-- title:
--   D module Submission.Multiscale.PlanStageLocalCodes
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_cd.hex_9e.Def_DSubmissionMultiscalePlanStageTrees
import Definitions.hex_e0.hex_18.Def_DSubmissionMultiscalePlanStageLocalCodesDry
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
`PlannerSpec.stage_trees` without hypotheses. -/

namespace Multiscale.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM Multiscale.PlannerSpec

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

end Multiscale.PlanStageTrees


