-- Prove2me | solution 2 for QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:45.443658+00:00
-- url     : https://prove2.me/submissions/c42f259d-fbfd-4cc3-8714-796bb40e9204

import Mathlib
import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_1d.hex_ba.Def_QEC_Distillation_Universality_OneQubitPhase
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
theorem solution (theta : Real) (psi : QubitSpace) :
    phaseShiftLinearEquiv theta psi = phaseShiftOperator theta psi := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold phaseShiftLinearEquiv; try unfold theta; try unfold psi; first | rfl | simp_all | ring | omega | grind | aesop)
