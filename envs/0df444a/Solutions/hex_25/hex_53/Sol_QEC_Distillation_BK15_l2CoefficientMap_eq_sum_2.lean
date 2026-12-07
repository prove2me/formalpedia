-- Prove2me | solution 2 for QEC.Distillation.BK15.l2CoefficientMap_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:11:50.587765+00:00
-- url     : https://prove2.me/submissions/cd5ee30f-c130-4206-99d5-344abaefd310

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.BK15
open QEC Coding
theorem solution (b : Sum (Fin 4) QuadraticIndex → Bit) :
    l2CoefficientMap b = ∑ g : Sum (Fin 4) QuadraticIndex, b g • l2Generator g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
