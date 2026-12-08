-- Prove2me | solution 3 for QEC.Distillation.OneQubitMagic.card_signedAxisPermutation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:52.708482+00:00
-- url     : https://prove2.me/submissions/f498e595-c9ff-4993-a62c-6bf8c6e8bd32

import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
set_option autoImplicit false
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
open scoped BigOperators
theorem solution : Fintype.card SignedAxisPermutation = 48 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold SignedAxisPermutation; first | rfl | omega | ring | norm_num | simp_all | grind)
