-- Prove2me | Definitions.hex_f3.hex_9d.Def_Physlib_CompatMatrix433
-- name    : Physlib_CompatMatrix433
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:11:18.733108+00:00
-- url     : https://prove2.me/theorems/f39d4f0c-564c-528a-a189-ee8ba9f89ec9
-- title:
--   Positivity under matrix congruence
-- statement:
--   Congruence by a matrix preserves positive semidefiniteness. The proof uses the finite support of each test vector, so the output index type can be infinite.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L361-L366

import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped Matrix

namespace Matrix.PosSemidef

theorem mul_mul_conjTranspose_finsupp
    {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R] [Fintype n]
    {A : Matrix n n R} (hA : A.PosSemidef) (B : Matrix m n R) :
    (B * A * Bᴴ).PosSemidef := by
  classical
  refine ⟨?_, fun x ↦ ?_⟩
  · simpa only [conjTranspose_conjTranspose] using isHermitian_conjTranspose_mul_mul Bᴴ hA.1
  · let C : Matrix x.support n R := B.submatrix (↑) id
    have hC := hA.mul_mul_conjTranspose_same C
    have hSub : C * A * Cᴴ = (B * A * Bᴴ).submatrix (↑) (↑) := rfl
    rw [hSub] at hC
    simpa [Finsupp.sum, ← Finset.sum_attach x.support] using hC.2 (x.subtypeDomain fun i ↦ i ∈ x.support)

end Matrix.PosSemidef


