-- Prove2me | solution 3 for QECCertificates.lp2HZ_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:26.215271+00:00
-- url     : https://prove2.me/submissions/862e78bd-4cf5-4a24-a494-dfd7f65cff31

module
public import Definitions.hex_63.hex_09.Def_LeanPool_QECCertificates_GF2_HGP
public import Definitions.hex_ca.hex_13.Def_LeanPool_QECCertificates_GF2_LiftedProduct
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {G : Type*} [Group G]
theorem solution (a b : G → ZMod 2) (σ τ : G) :
    lp2HZ a b σ (Sum.inr τ) = leftMulMat a τ σ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lp2HZ; try unfold Sum.inr; try unfold leftMulMat; first | rfl | ring | abel | norm_num | simp_all | grind)
