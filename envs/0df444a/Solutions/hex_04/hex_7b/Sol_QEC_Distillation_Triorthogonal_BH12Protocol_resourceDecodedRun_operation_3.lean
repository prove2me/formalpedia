-- Prove2me | solution 3 for QEC.Distillation.Triorthogonal.BH12Protocol.resourceDecodedRun_operation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:08:15.525994+00:00
-- url     : https://prove2.me/submissions/8a02d4be-00fa-4efe-9ae9-c539d10ec93d

import Definitions.hex_fa.hex_b8.Def_QEC_Distillation_Triorthogonal_EvenFamily
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_ed.hex_1e.Def_QEC_Distillation_Triorthogonal_Protocol
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open QEC.Distillation.Triorthogonal.BH12Protocol
open Semantics
open Coding
open Coding.PauliSymplectic
open BH12EvenFamily
open BH12NoisyInjection
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u
theorem solution (q : Nat)
    (inputs : ResourceInput (resourceCount q) Qubit.QubitSpace) :
    (resourceDecodedRun q inputs).operation = decodedOperation q := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold resourceDecodedRun; try unfold inputs; try unfold operation; first | rfl | ring | abel | norm_num | simp_all | grind)
