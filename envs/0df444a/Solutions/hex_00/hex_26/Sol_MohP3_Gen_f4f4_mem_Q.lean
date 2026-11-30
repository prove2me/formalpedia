-- Prove2me | solution 1 for MohP3.Gen.f4f4_mem_Q
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:09:57.068137+00:00
-- url     : https://prove2.me/submissions/8537bce2-4439-43f7-8e00-7c8520255892

module
public import Mathlib
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
public import Theorems.hex_8a.hex_44.Thm_MohP3_Gen_H1_mem
public import Theorems.hex_7b.hex_b2.Thm_MohP3_Gen_H2_mem
public import Theorems.hex_0b.hex_70.Thm_MohP3_Gen_mem_of_nsmul_mem
public import Theorems.hex_72.hex_55.Thm_MohP3_Gen_cert_44

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MohP3 MohP3.Gen
variable {A : Type*} [CommRing A]
variable (x y z : A)
variable [Algebra ℚ A]
namespace MohP3.Gen
theorem _root_.solution : f4 x y z * f4 x y z ∈ Q x y z := by
  refine mem_of_nsmul_mem (n := 13122) (by norm_num) ?_
  rw [show (((13122 : ℕ)) : A) = (13122 : A) by norm_num, cert_44]
  exact (Q x y z).add_mem (Ideal.mul_mem_left _ _ (H1_mem x y z))
    (Ideal.mul_mem_left _ _ (H2_mem x y z))
end MohP3.Gen
