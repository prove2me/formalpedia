-- Prove2me | solution 3 for SZ.mk_nat_arrow_bool
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:38.491479+00:00
-- url     : https://prove2.me/submissions/cd9d9c79-c285-4d21-b970-c278b0867eb3

import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Mathlib.Algebra.AlgebraicCard
import Mathlib.SetTheory.Cardinal.Continuum
import Definitions.hex_cf.hex_c5.Def_SZ_CoverTree
set_option autoImplicit false
open SZ
open Filter Topology
theorem solution : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Cardinal.mk; try unfold Bool; try unfold Cardinal.continuum; first | rfl | omega | ring | norm_num | simp_all | grind)
