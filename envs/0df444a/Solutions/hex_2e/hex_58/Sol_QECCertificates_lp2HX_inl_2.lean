-- Prove2me | solution 2 for QECCertificates.lp2HX_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:13.270673+00:00
-- url     : https://prove2.me/submissions/81feed7a-5481-4cfc-895b-a82b3bd17bac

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
