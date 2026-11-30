-- Prove2me | solution 1 for BN.IsCompletelyPositive.smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:55:20.801984+00:00
-- url     : https://prove2.me/submissions/55731aaf-1fc0-4d2d-a652-c1c74417601d

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C : Matrix n n ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hC : IsCompletelyPositive C) : IsCompletelyPositive (r • C) := by
  obtain ⟨q, p, hp, rfl⟩ := hC
  refine ⟨q, fun a ↦ √r • p a, ?_, ?_⟩
  · intro a i
    exact mul_nonneg (Real.sqrt_nonneg r) (hp a i)
  · simp [Finset.smul_sum, smul_vecMulVec, vecMulVec_smul, smul_smul,
      Real.mul_self_sqrt hr]
end IsCompletelyPositive
end BN
