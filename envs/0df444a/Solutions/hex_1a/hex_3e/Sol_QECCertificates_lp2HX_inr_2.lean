-- Prove2me | solution 2 for QECCertificates.lp2HX_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:58.727241+00:00
-- url     : https://prove2.me/submissions/48284b8e-e92e-4b55-b50d-eb2ad3d0e790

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
    lp2HX a b σ (Sum.inr τ) = rightMulMat b σ τ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
