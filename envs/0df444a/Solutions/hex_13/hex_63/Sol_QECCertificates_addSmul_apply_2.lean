-- Prove2me | solution 2 for QECCertificates.addSmul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:35:05.658488+00:00
-- url     : https://prove2.me/submissions/3464a37e-c3c5-4a74-accc-3834e1f95674

module
public import Definitions.hex_34.hex_8b.Def_LeanPool_QECCertificates_RowspaceKernel
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (v r : Vec n) (c : ZMod 2) (i : Fin n) :
    addSmul v r c i = v i + c * r i := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
