-- Prove2me | solution 3 for QEC.Coding.PauliErrorPath.stateAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:52.372712+00:00
-- url     : https://prove2.me/submissions/a3ba40aa-bc04-424b-b30b-aaa9c8a97faf

import Definitions.hex_cc.hex_d4.Def_QEC_Coding_Stabilizer_LocalHamiltonian
import Definitions.hex_27.hex_bd.Def_QEC_Coding_Stabilizer_Distance
import Definitions.hex_84.hex_11.Def_QEC_Coding_Stabilizer_ErrorPath
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open PauliSymplectic
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
open QEC.Coding.PauliErrorPath
theorem solution (γ : PauliErrorPath (ι := ι)) :
    γ.stateAt 0 = binaryOne := by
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
  | (try unfold stateAt; try unfold binaryOne; first | rfl | simp_all | ring | omega | grind | aesop)
