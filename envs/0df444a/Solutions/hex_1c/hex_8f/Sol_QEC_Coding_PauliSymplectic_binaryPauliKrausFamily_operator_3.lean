-- Prove2me | solution 3 for QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:21:13.713917+00:00
-- url     : https://prove2.me/submissions/15109db5-9646-496a-9f7f-69658883a672

import Definitions.hex_4f.hex_37.Def_QEC_Coding_Stabilizer_Detectability
import Definitions.hex_d3.hex_f7.Def_QEC_Coding_Stabilizer_Correctability
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open QEC.Coding.PauliSymplectic
open scoped ComplexConjugate
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution {α : Type v} [Fintype α]
    (E : α → Binary ι) (amp : α → Complex) (a : α) :
    (binaryPauliKrausFamily E amp).operator a = amp a • toQubitOperator (E a) := by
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
  | (try unfold binaryPauliKrausFamily; try unfold amp; try unfold operator; first | rfl | ring | abel | norm_num | simp_all | grind)
