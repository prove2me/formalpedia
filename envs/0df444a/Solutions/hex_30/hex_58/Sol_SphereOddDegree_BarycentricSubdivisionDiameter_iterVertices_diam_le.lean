-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_diam_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:55.642713+00:00
-- url     : https://prove2.me/submissions/2f34351e-1c6f-4086-b3a0-9be55595b7d2

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Theorems.hex_f9.hex_18.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_contractionFactor_nonneg
import Theorems.hex_b0.hex_e4.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_stepVertices_diam_le
import Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
import Theorems.hex_96.hex_bc.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_succ
attribute [local simp] SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n N : ℕ)
    (πs : Fin N → Equiv.Perm (Fin (n + 1))) (V : Fin (n + 1) → E) :
    Metric.diam (Set.range (iterVertices n N πs V))
      ≤ (contractionFactor n) ^ N * Metric.diam (Set.range V) := by
  induction' N with N ih
  · simp [iterVertices]
  · rw [iterVertices_succ]
    refine le_trans (stepVertices_diam_le n (iterVertices n N (fun i => πs i.castSucc) V) (πs (Fin.last N))) ?_
    have h_ih := ih (fun i => πs i.castSucc)
    have h_mul := mul_le_mul_of_nonneg_left h_ih (contractionFactor_nonneg n)
    rw [pow_succ', mul_assoc]
    exact h_mul
end SphereOddDegree.BarycentricSubdivisionDiameter
