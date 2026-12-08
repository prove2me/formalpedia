-- Prove2me | solution 3 for Auto.aux_aToLambda.indexPerm_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:53.046607+00:00
-- url     : https://prove2.me/submissions/23d8af8a-e3a4-4618-a6ca-441f387f9d37

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
theorem solution (d : ℕ) (i : Fin (d + 1)) :
    indexPerm d i 0 = i := by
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
  | (try unfold indexPerm; first | rfl | simp_all | ring | omega | grind | aesop)
