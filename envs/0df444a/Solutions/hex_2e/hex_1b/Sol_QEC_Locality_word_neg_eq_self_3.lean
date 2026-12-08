-- Prove2me | solution 3 for QEC.Locality.word_neg_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:02.176273+00:00
-- url     : https://prove2.me/submissions/9f20d9dd-563c-4c92-b052-c35a94ffcee2

import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Definitions.hex_2d.hex_fd.Def_QEC_Locality_CorrectableRegions_LocalPauliErasureTransfer
set_option autoImplicit false
open QEC QEC.Locality
open scoped TensorProduct BigOperators
open QEC Semantics
open Coding
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution {α : Type u} [Fintype α]
    (x : Coding.Word (ZMod 2) α) : -x = x := by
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
