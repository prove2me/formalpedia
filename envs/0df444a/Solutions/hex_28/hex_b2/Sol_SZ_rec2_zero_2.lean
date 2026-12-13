-- Prove2me | solution 2 for SZ.rec2_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:37.425485+00:00
-- url     : https://prove2.me/submissions/809b9560-1b7d-420f-9431-74cb8980b142

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Mathlib.Tactic.LinearCombination
import Definitions.hex_86.hex_e5.Def_SZ_Trace
set_option autoImplicit false
open SZ
theorem solution (A B t₀ t₁ : ℤ) : rec2 A B t₀ t₁ 0 = t₀ := by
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
  | (try unfold rec2; first | rfl | simp_all | ring | omega | grind | aesop)
