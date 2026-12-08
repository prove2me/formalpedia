-- Prove2me | solution 3 for QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:22:13.02606+00:00
-- url     : https://prove2.me/submissions/98919240-2475-4b11-9a9f-f8a29a0140b8

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u
open QEC.Semantics.FiniteSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution (S : FiniteSubsystem ι)
    (A : Operator S.selectedSystem) (h : S.selectedSystem) :
    S.extendLocal A (S.localEmbedding h) = S.localEmbedding (A h) := by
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
  | (try unfold S.extendLocal; try unfold S.localEmbedding; first | rfl | ring | abel | norm_num | simp_all | grind)
