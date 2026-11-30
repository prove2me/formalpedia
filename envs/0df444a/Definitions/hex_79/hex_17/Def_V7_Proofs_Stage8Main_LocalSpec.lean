-- Prove2me | Definitions.hex_79.hex_17.Def_V7_Proofs_Stage8Main_LocalSpec
-- name    : V7_Proofs_Stage8Main_LocalSpec
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:30:36.476134+00:00
-- url     : https://prove2.me/theorems/7917836e-6e1c-533d-aaa3-de4a88ffc26d
-- title:
--   Local Spec
-- statement:
--   Definitions and structural lemmas for Local Spec, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalSpec.lean

import Definitions.hex_cd.hex_5c.Def_V7_Proofs_Stage8Main_RuntimeMachine
set_option autoImplicit true
namespace V7.Stage8Main
noncomputable def runtimeCoefficient (data : RuntimeData d) : ℝ :=
  if hp2 : data.input.p < 2 then
    4 / Real.sqrt (data.input.p - 1) + 2
  else if hpEq : data.input.p = 2 then
    euclideanConstant
  else
    aboveConstant data.input.p
      (lt_of_le_of_ne (le_of_not_gt hp2) (Ne.symm hpEq))
structure LocalRunSpec (data : RuntimeData d)
    (state : RuntimeControllerState d)
    (inst : PositiveInstance data.input.p d data.input.x0) where
  report : TrialReport d
  executes : (runtimeTrial data state).Executes (state.M data) (state.D data)
    data.cached inst.oracle report
  certificate : TrialCertificate data.input.eps data.input.p
    (state.M data) (state.D data) inst.L inst.R data.cached inst.oracle report
  complete : GuardLedgerComplete data.input.p report report.checkedGuards
  trace_nonempty : report.trace ≠ []
  calls_bound : (report.calls : ℝ) ≤ runtimeCoefficient data *
    (state.M data * state.D data / data.input.eps) ^
      (localCostExponent data.input.p)
end V7.Stage8Main


