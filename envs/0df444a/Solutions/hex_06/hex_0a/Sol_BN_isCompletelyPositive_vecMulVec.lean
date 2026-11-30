-- Prove2me | solution 1 for BN.isCompletelyPositive_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:31:36.49592+00:00
-- url     : https://prove2.me/submissions/460cdec2-dd32-443e-9f17-71da03eb36e4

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
theorem _root_.solution {p : n → ℝ} (hp : 0 ≤ p) :
    IsCompletelyPositive (vecMulVec p p) :=
  ⟨1, fun _ ↦ p, fun _ i ↦ hp i, by simp⟩
end BN
