-- Prove2me | Definitions.hex_04.hex_f1.Def_DSubmissionCubePlanStageTrees
-- name    : DSubmissionCubePlanStageTrees
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:40:53.478645+00:00
-- url     : https://prove2.me/theorems/04f1db2a-ff98-5629-867a-bd1191c45958
-- title:
--   D module Submission.Cube.PlanStageTrees
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_cd.hex_9e.Def_DSubmissionMultiscalePlanStageTrees
import Definitions.hex_ca.hex_7b.Def_DSubmissionCubePlanStageTreesDry
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_de.hex_d8.Def_DSubmissionMultiscalePlanStageTreesDry
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false

/-! # Work item D2: the trees stage

`stage_trees'` is `PlannerSpec.stage_trees` for any numeric interface `LocalCodes` of the
free-rectangle local labels (`PlanStageTreesDry`). Everything else of the stage (block states,
both trees, flags, folds, the leaf search and the directory filter) is derived without
hypotheses.

Open: an instance `localCodes : LocalCodes`. Its fields are, for key `e < nK k`:
* `srcC k e l = labelCode (srcLoc k e l)`: per position `p`, off `D` the common letter
  (`labelCode` of `σ.common`, stored in the key encoding), on `D` the letter
  `Coset.ins form_p flip_p (part x p)` with `x = unpackLocal (ell k e) l`, i.e. bits
  `dOff p ..< dOff p + r_p - 1` of `l` with the parity bit inserted at the pivot of `form_p`
  (form, flip and `dOff` are stored in the key encoding); summed with the shifts `off p`;
* `dstW k j u ≠ 0 ↔ Dst (key k j) (labelOf u)`: letters off `D` equal the common ones and
  `dot(form_p, y_p) + flip_p = 1` on `D` (`colN`-style word, a count over `L` positions);
* `pkW k j u = pack (ell) (localOf ...)`: per `p ∈ D` drop the pivot bit of the letter
  (`Coset.drop`) and place the `r_p - 1` remaining bits at `dOff p`;
each with a `Dry` derivation on any bench reaching `b3` (bit loops over `L` positions and
`labelBits`, as in `PlanStageTreesKit`).

Cube port of `Multiscale/PlanStageTrees.lean` (credit to its authors). Only the declarations that
read the width plan are copied, with `Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}`
replaced by the cube modules (cube read-backs of the parameter tuple in
`Cube/PlanPortFacts3.lean`); cube names in `Cube.PlanStageTrees` shadow the multiscale ones. -/

namespace Cube.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM Cube.PlannerSpec
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol
  TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
open Multiscale.PlanStageTrees

/-- **D2** (`PlannerSpec.stage_trees`), given the local-label numerics. -/
theorem stage_trees' (Lc : LocalCodes) : b3.Dry small TTrees trees := stage_trees_of Lc

end Cube.PlanStageTrees


