-- Prove2me | solution 2 for QEC.Distillation.OneQubitMagic.hResourceTransport_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.555474+00:00
-- url     : https://prove2.me/submissions/2ba7c4e2-7bc9-40a0-b2bf-cf5bf5f49fbb

import Mathlib
import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_19.hex_53.Def_QEC_Distillation_Universality_HResourcePhase
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
theorem solution (psi : QubitSpace) :
    hResourceTransport psi = hadamardOperator (phaseOperator psi) := by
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
  | (try unfold psi; try unfold phaseOperator; first | rfl | simp_all | ring | omega | grind | aesop)
