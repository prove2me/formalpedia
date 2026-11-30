-- Prove2me | Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
-- name    : V7_Proofs_Stage1E03_Correctness
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:11:13.639956+00:00
-- url     : https://prove2.me/theorems/1a70e49c-c0e6-47c2-b8b1-849722c4482e
-- title:
--   Correctness
-- statement:
--   Definitions and structural lemmas for Correctness, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
set_option autoImplicit true
namespace V7
namespace Stage1E03
noncomputable local instance correctnessPropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
noncomputable def sourceU (inst : PositiveInstance 2 d x0) (M : ℝ)
    (n : ℕ) : Point d :=
  (sourceEstimateState inst.oracle M x0 n).accelerated
noncomputable def sourceNewTrace (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) : List (Observation d) :=
  let cfg := O3.stage9ExecutionConfig n inst.oracle M (sourceU inst M n)
  (List.range n).map fun j =>
    inst.oracle.observe (O3.ogmgState cfg (j + 1)).current
noncomputable def sourceInterpolationSchedule
    (inst : PositiveInstance 2 d x0) (M : ℝ) (n : ℕ) :
    List (ObservableGuardCheck d) :=
  let cfg := O3.stage9ExecutionConfig n inst.oracle M (sourceU inst M n)
  allInterpolationChecks n fun i =>
    inst.oracle.observe (O3.ogmgState cfg i).current
noncomputable def sourceTerminalObservation
    (inst : PositiveInstance 2 d x0) (M : ℝ) (n : ℕ) : Observation d :=
  let cfg := O3.stage9ExecutionConfig n inst.oracle M (sourceU inst M n)
  inst.oracle.observe (O3.ogmgV cfg n)
noncomputable def sourceTerminalGuard
    (inst : PositiveInstance 2 d x0) (M : ℝ) (n : ℕ) :
    ObservableGuardCheck d :=
  let cfg := O3.stage9ExecutionConfig n inst.oracle M (sourceU inst M n)
  terminalCheck (inst.oracle.observe (O3.ogmgState cfg n).current)
    (inst.oracle.observe (O3.ogmgV cfg n))
noncomputable def sourcePlannedTrace (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) : List (Observation d) :=
  phaseATraceFrom inst M 0 n ++ sourceNewTrace inst M n ++
    [sourceTerminalObservation inst M n]
noncomputable def sourceGuardSchedule (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) : List (ObservableGuardCheck d) :=
  phaseAGuardsFrom inst M 0 n ++ sourceInterpolationSchedule inst M n ++
    [sourceTerminalGuard inst M n]
def FullReportShape (inst : PositiveInstance 2 d x0) (eps M : ℝ)
    (n : ℕ) (report : TrialReport d) : Prop :=
  (∃ r < n, ∃ failed,
    FailureLedger 2 M report failed ∧ GuardPairsInTrace report ∧
    failed.kind = .upperModel ∧
    report.trace <+: sourcePlannedTrace inst M n ∧
    report.checkedGuards <+: sourceGuardSchedule inst M n ∧
    report.trace.length = 2 * (r + 1) ∧
    report.checkedGuards.length = r + 1) ∨
  (∃ failed, FailureLedger 2 M report failed ∧ GuardPairsInTrace report ∧
    failed.kind = .interpolation ∧
    report.trace = phaseATraceFrom inst M 0 n ++ sourceNewTrace inst M n ∧
    report.checkedGuards <+: sourceGuardSchedule inst M n) ∨
  (∃ failed, FailureLedger 2 M report failed ∧ GuardPairsInTrace report ∧
    failed.kind = .terminalDescent ∧
    report.trace = sourcePlannedTrace inst M n ∧
    report.checkedGuards = sourceGuardSchedule inst M n) ∨
  (∃ terminal, report.outcome = .success terminal ∧
    terminal = inst.oracle.observe
      (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M
        (sourceU inst M n)) n).current ∧
    report.trace = sourcePlannedTrace inst M n ∧
    report.checkedGuards = sourceGuardSchedule inst M n ∧ GuardPairsInTrace report ∧
    (∀ check ∈ report.checkedGuards, CheckHolds 2 M check) ∧
    lpNorm 2 terminal.gradient ≤ eps) ∨
  ∃ terminal, report.outcome = .radius terminal ∧
    terminal = inst.oracle.observe
      (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M
        (sourceU inst M n)) n).current ∧
    report.trace = sourcePlannedTrace inst M n ∧
    report.checkedGuards = sourceGuardSchedule inst M n ∧ GuardPairsInTrace report ∧
    (∀ check ∈ report.checkedGuards, CheckHolds 2 M check) ∧
    eps < lpNorm 2 terminal.gradient
end Stage1E03
end V7


