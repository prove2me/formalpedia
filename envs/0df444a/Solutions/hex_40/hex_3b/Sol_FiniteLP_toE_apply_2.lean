-- Prove2me | solution 2 for FiniteLP.toE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:37.524829+00:00
-- url     : https://prove2.me/submissions/a35dab27-1803-4d06-967e-1d363cbfe0a6

module
public import Mathlib
public import Definitions.hex_e4.hex_b4.Def_FractionalLib_FiniteLPDuality
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
open Finset
open FiniteLP
theorem solution {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : toE f i = f i := by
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
  | (try unfold toE; first | rfl | simp_all | ring | omega | grind | aesop)
