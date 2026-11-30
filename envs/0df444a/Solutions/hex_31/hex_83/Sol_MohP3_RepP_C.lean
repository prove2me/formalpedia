-- Prove2me | solution 1 for MohP3.RepP_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:27:34.747683+00:00
-- url     : https://prove2.me/submissions/230f45fa-2c4c-483c-888e-49a1ba528114

module
public import Definitions.hex_2b.hex_56.Def_MohP3_GenClosure
public import Definitions.hex_af.hex_42.Def_MohP3_IndependenceK
public import Definitions.hex_08.hex_01.Def_MohP3_GlobalK
public import Theorems.hex_9e.hex_24.Thm_MohP3_rho_k_C
public import Theorems.hex_69.hex_0c.Thm_MohP3_rho_k_xk
public import Theorems.hex_ab.hex_4a.Thm_MohP3_rho_k_yk
public import Theorems.hex_bf.hex_b4.Thm_MohP3_rho_k_zk
public import Theorems.hex_ca.hex_be.Thm_MohP3_iotaK_X
public import Theorems.hex_eb.hex_04.Thm_MohP3_iotaK_C
attribute [local simp] MohP3.rho_k_C
attribute [local simp] MohP3.rho_k_xk
attribute [local simp] MohP3.rho_k_yk
attribute [local simp] MohP3.rho_k_zk
attribute [local simp] MohP3.iotaK_X
attribute [local simp] MohP3.iotaK_C

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
variable (k : Type*) [Field k] [CharZero k]
omit [CharZero k]
namespace MohP3
theorem _root_.solution (a : k) : RepP k (MvPolynomial.C a) := by
  refine ⟨![Polynomial.C a, 0, 0, 0, 0, 0, 0, 0], 0, ?_⟩
  simp [Fin.sum_univ_eight, hhK, Gen.hh]
end MohP3
