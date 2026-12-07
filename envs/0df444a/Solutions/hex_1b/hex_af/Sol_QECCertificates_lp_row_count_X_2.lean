-- Prove2me | solution 2 for QECCertificates.lp_row_count_X
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:25.389421+00:00
-- url     : https://prove2.me/submissions/c0b47f39-8a86-4572-a546-3cfa81b4cb15

module
public import Definitions.hex_63.hex_09.Def_LeanPool_QECCertificates_GF2_HGP
public import Definitions.hex_ca.hex_13.Def_LeanPool_QECCertificates_GF2_LiftedProduct
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {G : Type*} [Group G]
omit [Group G]
theorem solution [Fintype G] {mA mB : ℕ} :
    Fintype.card ((Fin mA × Fin mB) × G) = mA * mB * Fintype.card G := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
