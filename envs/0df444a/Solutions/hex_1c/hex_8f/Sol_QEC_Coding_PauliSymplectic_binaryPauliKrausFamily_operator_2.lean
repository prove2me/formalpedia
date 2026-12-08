-- Prove2me | solution 2 for QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:40:34.226914+00:00
-- url     : https://prove2.me/submissions/dd7eefff-9b74-4f9e-87c0-d5b90fada6fa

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
  first | rfl | exact Iff.rfl | (ext; rfl)
