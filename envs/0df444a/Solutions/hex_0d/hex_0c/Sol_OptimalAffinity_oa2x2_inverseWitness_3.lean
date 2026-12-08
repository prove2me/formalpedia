-- Prove2me | solution 3 for OptimalAffinity.oa2x2_inverseWitness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:29:41.841803+00:00
-- url     : https://prove2.me/submissions/23a85ef0-1f43-4ad4-b2ce-43431bda48bf

module
public import Mathlib
public import Definitions.hex_45.hex_8b.Def_proofs_OptimalAffinity_Source
set_option autoImplicit true
@[expose] public section
public section
open OptimalAffinity
theorem solution :
    (-1 : ℤ) * 1 + 2 * 1 = 1 ∧
    (-1 : ℤ) * 2 + 2 * 1 = 0 ∧
    (1 : ℤ) * 1 + (-1) * 1 = 0 ∧
    (1 : ℤ) * 2 + (-1) * 1 = 1 := by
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
