-- Prove2me | solution 3 for QECCertificates.lp2HX_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:25.301402+00:00
-- url     : https://prove2.me/submissions/9544c697-c244-4177-8449-f4038bbb4d1e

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
    lp2HX a b σ (Sum.inl τ) = leftMulMat a σ τ := by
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
  | (try unfold lp2HX; try unfold Sum.inl; try unfold leftMulMat; first | rfl | ring | abel | norm_num | simp_all | grind)
