-- Prove2me | solution 3 for LeanPool.ListEdgeColoringComplete.canonicalPerm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:57.792192+00:00
-- url     : https://prove2.me/submissions/f2f48864-fe5c-489f-ac7d-3422b5535e0f

module
public import Definitions.hex_cf.hex_56.Def_LeanPool_ListEdgeColoringComplete_Certificate
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.LinearAlgebra.Vandermonde
public import Definitions.hex_29.hex_28.Def_LeanPool_ListEdgeColoringComplete_Polynomial
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.ListEdgeColoringComplete
open MvPolynomial Finset
variable {V : Type*} [DecidableEq V] {n : ℕ}
omit [DecidableEq V]
theorem solution (f : V ≃ Fin n) (u : V) (k : Fin n) :
    canonicalPerm f u k = canonicalRow (f u) k := by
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
  | (try unfold canonicalPerm; try unfold canonicalRow; first | rfl | simp_all | ring | omega | grind | aesop)
