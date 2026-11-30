-- Prove2me | Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
-- name    : V7_Proofs_Stage1E03_Shapes
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:09:39.539242+00:00
-- url     : https://prove2.me/theorems/9a67f547-7cc3-5fd2-8c13-ab82d8ac117a
-- title:
--   Shapes
-- statement:
--   Definitions and structural lemmas for Shapes, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Shapes.lean

import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
set_option autoImplicit true
namespace V7
namespace Stage1E03
noncomputable local instance shapesPropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
noncomputable def phaseATraceFrom (inst : PositiveInstance 2 d x0)
    (M : ℝ) (k fuel : ℕ) : List (Observation d) :=
  (List.range fuel).flatMap fun j =>
    [inst.oracle.observe (estimateQuery M x0 (k + j)
      (sourceEstimateState inst.oracle M x0 (k + j))),
     inst.oracle.observe
      (sourceEstimateState inst.oracle M x0 (k + j + 1)).accelerated]
noncomputable def phaseAGuardsFrom (inst : PositiveInstance 2 d x0)
    (M : ℝ) (k fuel : ℕ) : List (ObservableGuardCheck d) :=
  (List.range fuel).map fun j =>
    upperCheck
      (inst.oracle.observe (estimateQuery M x0 (k + j)
        (sourceEstimateState inst.oracle M x0 (k + j))))
      (inst.oracle.observe
        (sourceEstimateState inst.oracle M x0 (k + j + 1)).accelerated)
def FailureLedger (p M : ℝ) (report : TrialReport d)
    (failed : ObservableGuardCheck d) : Prop :=
  report.outcome = .scale failed ∧
  report.checkedGuards.getLast? = some failed ∧
  (∀ check ∈ report.checkedGuards.dropLast, CheckHolds p M check) ∧
  ¬ CheckHolds p M failed
def GuardPairsInTrace (report : TrialReport d) : Prop :=
  ∀ check ∈ report.checkedGuards,
    check.xPair ∈ report.trace ∧ check.yPair ∈ report.trace
end Stage1E03
end V7


