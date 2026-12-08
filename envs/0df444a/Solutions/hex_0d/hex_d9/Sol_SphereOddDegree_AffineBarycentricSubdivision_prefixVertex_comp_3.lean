-- Prove2me | solution 3 for SphereOddDegree.AffineBarycentricSubdivision.prefixVertex_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:33.241685+00:00
-- url     : https://prove2.me/submissions/8e671b1a-fc0a-4937-b74b-7b2192dcdc1a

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
  | (try unfold prefixVertex; try unfold trans; first | rfl | omega | ring | norm_num | simp_all | grind)
