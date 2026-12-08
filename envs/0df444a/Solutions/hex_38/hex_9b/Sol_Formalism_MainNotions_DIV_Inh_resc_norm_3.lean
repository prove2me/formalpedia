-- Prove2me | solution 3 for Formalism.MainNotions.DIV.Inh.resc_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:38.81666+00:00
-- url     : https://prove2.me/submissions/fcef3c56-7661-47c1-985b-727c79b68856

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.MainNotions.ModuliIntegralCharts
variable (K : Type) [NormedField K] [IsUltrametricDist K] (s : ℝ) (hs : 0 < s)
theorem solution (x : WithAbs (rescAbs K s hs)) : ‖x‖ = ‖x.ofAbs‖ ^ s := by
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
  | (try unfold x.ofAbs; first | rfl | ring | abel | norm_num | simp_all | grind)
