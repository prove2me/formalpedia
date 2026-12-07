-- Prove2me | solution 2 for NewtonianLipschitz.swapYZIndex_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:33.196182+00:00
-- url     : https://prove2.me/submissions/a2c82f97-4ae3-48a1-80ab-6d6126e17889

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : swapYZIndex 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
