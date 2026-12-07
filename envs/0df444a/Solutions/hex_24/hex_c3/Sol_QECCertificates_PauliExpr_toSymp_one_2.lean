-- Prove2me | solution 2 for QECCertificates.PauliExpr.toSymp_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:30:24.231514+00:00
-- url     : https://prove2.me/submissions/db9998c6-d581-4c2f-b9f2-df63682b6319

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
