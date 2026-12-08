-- Prove2me | solution 3 for QEC.Distillation.BK15.l2CoefficientMap_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:04.652594+00:00
-- url     : https://prove2.me/submissions/3d1401d2-6054-45e6-abee-38105a74ec7e

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.BK15
open QEC Coding
theorem solution (b : Sum (Fin 4) QuadraticIndex → Bit) :
    l2CoefficientMap b = ∑ g : Sum (Fin 4) QuadraticIndex, b g • l2Generator g := by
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
  | (try unfold QuadraticIndex; try unfold l2Generator; first | rfl | omega | ring | norm_num | simp_all | grind)
