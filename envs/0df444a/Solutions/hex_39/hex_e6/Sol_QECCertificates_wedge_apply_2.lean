-- Prove2me | solution 2 for QECCertificates.wedge_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:00:56.61854+00:00
-- url     : https://prove2.me/submissions/b1e7076a-55df-49e0-8603-77c53eae4161

module
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
public import Definitions.hex_ea.hex_a8.Def_LeanPool_QECCertificates_GF2_KunnethCore
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open _root_.Matrix
open scoped BigOperators
variable {p q r s a b : ℕ}
theorem solution (L : Vec p →ₗ[ZMod 2] (Fin a → ZMod 2)) (X : VMat p s)
    (k : Fin a) (j : Fin s) : wedge L X (k, j) = L (colOf X j) k := by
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
  | (try unfold wedge; try unfold colOf; first | rfl | simp_all | ring | omega | grind | aesop)
