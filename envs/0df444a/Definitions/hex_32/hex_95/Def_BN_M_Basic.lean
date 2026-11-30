-- Prove2me | Definitions.hex_32.hex_95.Def_BN_M_Basic
-- name    : BN_M_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:12:33.262703+00:00
-- url     : https://prove2.me/theorems/3295810e-b2b9-5283-8723-2bb945e4b967
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
set_option autoImplicit true
namespace BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
def laplacianCoeff (X : Matrix n n ℝ) (i j : n) : ℝ :=
  if i < j ∧ X i j < 0 then (X i j) ^ 2 else 0
def M (X : Matrix n n ℝ) : Matrix n n ℝ :=
  X ⊙ X + ∑ i, ∑ j, laplacianCoeff X i j • vecMulVec (e i - e j) (e i - e j)
def ones : Matrix n n ℝ :=
  of fun _ _ => 1
end
end BN


