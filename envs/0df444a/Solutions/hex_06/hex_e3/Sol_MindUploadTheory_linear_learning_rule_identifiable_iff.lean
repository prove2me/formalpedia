-- Prove2me | solution 1 for MindUploadTheory.linear_learning_rule_identifiable_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:42:04.710156+00:00
-- url     : https://prove2.me/submissions/af84853e-3151-41e7-9b1f-b9ec6b6a8bf7

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped BigOperators

-- The map `θ ↦ (∑ k, Φ t k * θ k)_t` is definitionally `(Matrix.of Φ).mulVec`, and the family
-- `k ↦ (t ↦ Φ t k)` is definitionally the column family `(Matrix.of Φ).col`.
theorem solution (N p : Nat) (Φ : Fin N → Fin p → ℝ) :
    Function.Injective (fun θ : Fin p → ℝ => fun t : Fin N => ∑ k, Φ t k * θ k) ↔
      LinearIndependent ℝ (fun k : Fin p => fun t : Fin N => Φ t k) :=
  Matrix.mulVec_injective_iff (M := Matrix.of Φ)
