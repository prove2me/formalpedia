-- Prove2me | Definitions.hex_eb.hex_9f.Def_DSubmissionCubeFinal
-- name    : DSubmissionCubeFinal
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:35:27.535881+00:00
-- url     : https://prove2.me/theorems/eb9f276a-431a-58df-977b-afb36304d2bd
-- title:
--   D module Submission.Cube.Final
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_8a.hex_a2.Def_DSubmissionCubePlanStageCodes
import Definitions.hex_47.hex_4a.Def_DSubmissionCubePlanStageKeys
import Definitions.hex_81.hex_99.Def_DSubmissionCubePlanStageLocalCodes
import Definitions.hex_2c.hex_27.Def_DSubmissionCubePlanStageRanks
import Definitions.hex_bf.hex_f8.Def_DSubmissionCubePlanStageVTapes
import Definitions.hex_c7.hex_6e.Def_DSubmissionCubePlanStageEnds
import Definitions.hex_f5.hex_c8.Def_DSubmissionCubePlanStageRoutes
import Definitions.hex_c5.hex_af.Def_DSubmissionCubePlanStageSpectra
import Definitions.hex_8d.hex_44.Def_DSubmissionCubePlanStageLabels
import Definitions.hex_fe.hex_16.Def_DSubmissionCubeBankInst
import Definitions.hex_61.hex_08.Def_DSubmissionCubeCountingBank
import Definitions.hex_c1.hex_ed.Def_DSubmissionCubePlanAssemble
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

/-!
# The 2.2076 cube: final wiring

The proved (ported) planner stages fill `Cube.PlannerSpec.Stages`. The planner
fields of `Cube.TopLevel.Inputs` are rebuilt from a proved `Stages` (`toInputs`), the bank part is
`Cube.BankInst.mkBankFields`. The bank counting bounds are `Cube.Counting.bb_*`; the assembly stage is
passed as a hypothesis until it is proved.
-/

open Filter OAI.PowerSaving OAI.PowerSaving.RAM

namespace Cube.Final

open Cube.PlannerSpec

/-- All planner stages, from the ported proofs plus the assembly stage. -/
theorem stages_of (hA : b13.Dry small Prep target) : Stages :=
  ⟨Cube.PlanStageParams.stage_params, Cube.PlanStageCodes.stage_codes,
    Cube.PlanStageKeys.stage_keys, Cube.PlanStageTrees.stage_trees,
    Cube.PlanStageRanks.stage_ranks, Cube.PlanStageVTapes.stage_vtapes,
    Cube.PlanStageEnds.stage_ends', Cube.PlanStageRoutes.stage_routes',
    Cube.PlanStageSpectra.stage_spectra, Cube.PlanStageCharged.stage_charged',
    Cube.PlanStageLabels.stage_labels', stage_events, stage_grades, hA⟩

/-- The cube inputs from a proved `Stages` and the bank fields. -/
noncomputable def toInputs (H : Stages) (B : BankFields) : TopLevel.Inputs where
  plan := CPlan
  Q := Q
  prepare := (planner_of H).choose
  prepareWork := fun k => (planner_of H).choose_spec.choose * (planSize k + 1)
  prepareDegree := (planner_of H).choose_spec.choose_spec.choose
  prepare_ok := (planner_of H).choose_spec.choose_spec.choose_spec
  bank := B.bank
  bankOrd := B.bankOrd
  bankCalls := B.bankCalls
  bankDegree := B.bankDegree
  bank_ok := B.bank_ok
  widthConst := B.widthConst
  width_le := B.width_le
  weightConst := B.weightConst
  weight_le := B.weight_le
  prepareK := 2 * (planner_of H).choose_spec.choose
  prepareC := 0
  prepare_work_le := prepare_le_form _
  bankK := B.bankK
  bankC := B.bankC
  bank_work_le := B.bank_work_le

end Cube.Final

namespace Cube.Final

open Cube.PlannerSpec

/-- The bank fields: the concrete bank (`BankInst`) with the counting bounds (`Counting*`). -/
noncomputable def bankFields : BankFields :=
  Cube.BankInst.mkBankFields 2 Cube.Counting.bb_width_le 10 Cube.Counting.bb_weight_le
    (132 * 3000 + 124000000) 10 Cube.Counting.bb_bank_work_le

/-- The race statement at `cubeUpper`, given the assembly stage. -/
theorem race_bound_of (hA : b13.Dry small Prep target) :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((9409002501120211902568056984452382989669 : ℝ) /
            4262110802794192620739628339405243827532) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) :=
  Cube.TopLevel.race_bound_cube (toInputs (stages_of hA) bankFields)

end Cube.Final

namespace Cube.Final

/-- **The 2.2076 race statement**, unconditional. -/
theorem race_bound :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((9409002501120211902568056984452382989669 : ℝ) /
            4262110802794192620739628339405243827532) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) :=
  race_bound_of Cube.PlanAssemble.stage_assemble'

end Cube.Final


