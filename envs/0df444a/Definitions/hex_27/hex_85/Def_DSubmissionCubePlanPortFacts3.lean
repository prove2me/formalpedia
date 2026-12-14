-- Prove2me | Definitions.hex_27.hex_85.Def_DSubmissionCubePlanPortFacts3
-- name    : DSubmissionCubePlanPortFacts3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:35:36.814353+00:00
-- url     : https://prove2.me/theorems/2785e95a-bc97-5551-b54c-5f15bf09a4fa
-- title:
--   D module Submission.Cube.PlanPortFacts3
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

/-! # Cube read-backs of the parameter tuple for the ported tree stage (helper)

Cube analogues of the read-back lemmas `params_L`, `params_d`, `params_blk`, `params_r`,
`params_m`, `params_a`, `params_W`, `blk_look`, `r_look` of `Multiscale/PlanCanParams.lean`
(credit to its authors), for the cube tuple `Cube.PlannerSpec.params` (same slots). They are
read by the cube port of the D2 trees stage (`Cube/PlanStageTrees*.lean`,
`Cube/PlanStageLocalCodes*.lean`); proofs copied from there, with the cube
`Cube.PlanStageParams.blkN_eq`/`rN_eq`. -/

namespace Cube.PlanPortFacts3
open OAI.PowerSaving OAI.PowerSaving.RAM
open Cube.PlannerSpec
open Cube.Policy (beta L d)
noncomputable section

theorem params_L (k : ℕ) : (params k).1.2.1 = L k := rfl
theorem params_d (k : ℕ) : (params k).1.2.2 = d k := rfl
theorem params_blk (k : ℕ) : (params k).2.1.2.2.2.1 = Tape.tab (L k) (blkN k) := rfl
theorem params_r (k : ℕ) : (params k).2.1.2.2.2.2 = Tape.tab (L k) (rN k) := rfl
theorem params_m (k : ℕ) : (params k).2.2.2.2.1 = Cube.WidthPlan.m k := rfl
theorem params_a (k : ℕ) : (params k).2.2.2.2.2.2.2.1 = Cube.WidthPlan.a k := rfl
theorem params_W (k : ℕ) : (params k).2.2.2.2.2.2.2.2.1 = Cube.WidthPlan.W k := rfl

theorem blk_look (k : ℕ) (p : Fin (L k)) :
    (params k).2.1.2.2.2.1.look p 0 = Cube.WidthPlan.blk k p := by
  simp only [params_blk, Tape.look_tab, p.2, ↓reduceIte, Cube.PlanStageParams.blkN_eq]

theorem r_look (k : ℕ) (p : Fin (L k)) :
    (params k).2.1.2.2.2.2.look p 0 = (Cube.WidthPlan.shape k).r p := by
  simp only [params_r, Tape.look_tab, p.2, ↓reduceIte, Cube.PlanStageParams.rN_eq]

end
end Cube.PlanPortFacts3


