-- Prove2me | solution 2 for QECCertificates.sympWord_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:09.88895+00:00
-- url     : https://prove2.me/submissions/40de3db0-ccd0-468e-998f-eac0b2197d16

module
public import Definitions.hex_d7.hex_d1.Def_LeanPool_QECCertificates_GF2_KernelBasis
public import Definitions.hex_da.hex_30.Def_LeanPool_QECCertificates_Pauli_Expr
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (w : PauliWord n) : (sympWord w).2 = fun i => (Pauli.symp (w i)).2 := by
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
  | (try unfold sympWord; try unfold Pauli.symp; first | rfl | simp_all | ring | omega | grind | aesop)
