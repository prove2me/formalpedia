-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:07.453468+00:00
-- url     : https://prove2.me/submissions/b3d5a6ce-6138-4747-b6c8-bdb67b806b83

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
set_option autoImplicit true
open scoped BigOperators
open Equiv Equiv.Perm
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
theorem solution (n : ℕ) : (lastVertex n).val = n + 1 := by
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
  | (try unfold lastVertex; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
