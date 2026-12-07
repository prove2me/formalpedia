-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.prefixVertex_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:55:33.887051+00:00
-- url     : https://prove2.me/submissions/0dc4f86a-7bcb-4abc-a2f2-02d66b266907

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
theorem solution (n : ℕ) (π τ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    prefixVertex n (τ.trans π) k = fun i => π (prefixVertex n τ k i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
