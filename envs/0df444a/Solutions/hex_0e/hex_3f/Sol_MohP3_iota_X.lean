-- Prove2me | solution 1 for MohP3.iota_X
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T21:53:40.670694+00:00
-- url     : https://prove2.me/submissions/4f5b5843-5087-4c81-bdf9-bb7bbe7dc222

module
public import Definitions.hex_48.hex_77.Def_MohP3_Certificate
public import Definitions.hex_21.hex_7c.Def_MohP3_Closure
public import Theorems.hex_16.hex_a8.Thm_MohP3_rho_C
public import Theorems.hex_d6.hex_c4.Thm_MohP3_rho_x
public import Theorems.hex_32.hex_0d.Thm_MohP3_rho_y
public import Theorems.hex_23.hex_3e.Thm_MohP3_rho_z
attribute [local simp] MohP3.rho_C
attribute [local simp] MohP3.rho_x
attribute [local simp] MohP3.rho_y
attribute [local simp] MohP3.rho_z



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
namespace MohP3
theorem _root_.solution : iota Polynomial.X = y := by simp [iota]
end MohP3
