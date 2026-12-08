-- Prove2me | solution 4 for QECCertificates.lightVecs_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:01:04.01215+00:00
-- url     : https://prove2.me/submissions/71b9dfc5-d82e-4122-b39b-60360c81509c

module
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
public import Definitions.hex_aa.hex_6e.Def_LeanPool_QECCertificates_GF2_WeightEnum
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}
theorem solution (w : ℕ) : lightVecs 0 w = [0] := by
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
  | (try unfold lightVecs; first | rfl | simp_all | ring | omega | grind | aesop)
