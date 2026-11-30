-- Prove2me | Definitions.hex_d3.hex_c8.Def_V7_Proofs_Stage8Main_MainExecution
-- name    : V7_Proofs_Stage8Main_MainExecution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:47:19.149754+00:00
-- url     : https://prove2.me/theorems/d3c8127d-4e23-55a0-90ce-d4e96b6c3c39
-- title:
--   Main Execution
-- statement:
--   Definitions and structural lemmas for Main Execution, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/MainExecution.lean

import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
set_option autoImplicit true
namespace V7.Stage8Main
noncomputable def toAdmissible (input : MethodInput d)
    (inst : PositiveInstance input.p d input.x0)
    (hp : 1 < input.p) (heps : 0 < input.eps)
    (hsec : SecantInitialization input inst.oracle) :
    O3.AdmissibleInstance d input.p where
  f := inst.oracle.value
  grad := inst.oracle.gradient
  L := inst.L
  eps := input.eps
  x0 := input.x0
  z0 := input.z0
  M0 := input.M0
  p_gt_one := hp
  L_pos := inst.L_pos
  eps_pos := heps
  gradient_spec := inst.coordinateGradient
  convex := inst.convex
  minimizer_nonempty := inst.minimizerNonempty
  smooth := inst.smooth
  secant := hsec
end V7.Stage8Main


