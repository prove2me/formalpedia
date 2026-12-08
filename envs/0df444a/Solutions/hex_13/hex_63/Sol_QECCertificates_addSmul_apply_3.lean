-- Prove2me | solution 3 for QECCertificates.addSmul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:23.646075+00:00
-- url     : https://prove2.me/submissions/0e34424f-4232-454a-8416-7533c86ff2dc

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
  | (try unfold addSmul; first | rfl | simp_all | ring | omega | grind | aesop)
