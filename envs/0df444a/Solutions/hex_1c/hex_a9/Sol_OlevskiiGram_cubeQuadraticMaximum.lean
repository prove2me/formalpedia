-- Prove2me | solution 1 for OlevskiiGram.cubeQuadraticMaximum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:34:45.739542+00:00
-- url     : https://prove2.me/submissions/820c5d14-c2fb-4e5f-a497-2ee7366c277e

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_a6.hex_56.Thm_OlevskiiGram_trace_mul_realConvexCombination

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Apos : Matrix n n ℝ) :
    HasRealConvexDecomposition n →
    HasPositivePartSupportFunction A Apos →
      ∃ x : n → ℝ,
        InRealUnitCube x ∧ Apos.trace ≤ realQuadraticForm A x := by
  classical
  intro hdecomp hsupport
  rcases hsupport with ⟨_, hmax⟩
  rcases hmax with ⟨G, hGsym, hGbetween, htrace⟩
  rcases hdecomp G hGsym hGbetween with
    ⟨m, hm, p, q, hp, hpsum, hcube, hentry⟩
  have htrace_sum : Apos.trace = ∑ r, p r * realQuadraticForm A (q r) := by
    rw [← htrace]
    exact trace_mul_realConvexCombination A G p q hentry
  have hnonempty : (Finset.univ : Finset (Fin m)).Nonempty := by
    exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun r => realQuadraticForm A (q r)) hnonempty with
    ⟨r₀, _hr₀mem, hr₀max⟩
  refine ⟨q r₀, hcube r₀, ?_⟩
  rw [htrace_sum]
  calc
    ∑ r, p r * realQuadraticForm A (q r)
        ≤ ∑ r, p r * realQuadraticForm A (q r₀) := by
          exact Finset.sum_le_sum fun r _hr =>
            mul_le_mul_of_nonneg_left (hr₀max r (Finset.mem_univ r)) (hp r)
    _ = (∑ r, p r) * realQuadraticForm A (q r₀) := by
          rw [Finset.sum_mul]
    _ = realQuadraticForm A (q r₀) := by
          rw [hpsum, one_mul]
end OlevskiiGram
