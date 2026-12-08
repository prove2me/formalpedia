-- Prove2me | solution 3 for NewtonianLipschitz.swapYZIndex_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:23.439093+00:00
-- url     : https://prove2.me/submissions/5ba1961c-c5e7-4017-886c-93d4adf5cb8f

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : swapYZIndex 0 = 0 := by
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
  | (try unfold swapYZIndex; first | rfl | simp_all | ring | omega | grind | aesop)
