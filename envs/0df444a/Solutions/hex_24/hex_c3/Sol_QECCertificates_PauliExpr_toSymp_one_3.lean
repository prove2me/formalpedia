-- Prove2me | solution 3 for QECCertificates.PauliExpr.toSymp_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:36:13.979899+00:00
-- url     : https://prove2.me/submissions/26809810-bc27-4e35-9ab2-3d944da5a212

module
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Definitions.hex_da.hex_30.Def_LeanPool_QECCertificates_Pauli_Expr
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
open QECCertificates.PauliExpr
theorem solution : toSymp (.one : PauliExpr n) = 0 := by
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
  | (try unfold PauliExpr; first | rfl | simp_all | ring | omega | grind | aesop)
