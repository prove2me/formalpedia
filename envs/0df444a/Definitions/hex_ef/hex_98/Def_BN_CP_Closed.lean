-- Prove2me | Definitions.hex_ef.hex_98.Def_BN_CP_Closed
-- name    : BN_CP_Closed
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:59:18.504748+00:00
-- url     : https://prove2.me/theorems/ef986784-5d62-559e-af8f-abd88c7da222
-- title:
--   Closed
-- statement:
--   Definitions and structural lemmas for Closed, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
namespace BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
instance : FirstCountableTopology (Matrix n n ℝ) :=
  inferInstanceAs (FirstCountableTopology (n → n → ℝ))
instance : SequentialSpace (Matrix n n ℝ) :=
  inferInstanceAs (SequentialSpace (n → n → ℝ))
def nonnegativeUnitSphere : Set (n → ℝ) :=
  {p | 0 ≤ p ∧ ∑ i, p i ^ 2 = 1}
def rankOneGenerators : Set (Matrix n n ℝ) :=
  (fun p : n → ℝ ↦ vecMulVec p p) '' nonnegativeUnitSphere
end BN


