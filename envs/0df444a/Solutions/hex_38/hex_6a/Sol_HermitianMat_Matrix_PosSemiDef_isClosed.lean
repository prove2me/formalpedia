-- Prove2me | solution 1 for HermitianMat.Matrix.PosSemiDef_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:37.067483+00:00
-- url     : https://prove2.me/submissions/f7fdb4ae-7fe0-4b8d-81ff-8182c8decfbc

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

noncomputable section

/-!
Pure-Mathlib compatibility layer replacing the small subset of Physlib/QuantumInfo
declarations used inside internal proofs of `CVQKD`.

No declaration from this module appears in the statements of
`CVQKD.Discrete.Tests.refined_security` or
`CVQKD.Discrete.Tests.radial_covariance_security`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace
open Matrix hiding le_iff
/-! ### 1. OrderClosedTopology for RCLike under ComplexOrder -/
/-! ### 2. Partial traces and rank-one PSD matrices -/
/-! ### 3. Unbundled MatrixMap and Complete Positivity (for FiniteTwirl) -/
/-! ### 4. HermitianMat structure, inner product, order, trace, posPart/negPart -/
open HermitianMat
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem solution :
    IsClosed {M : Matrix n n ℂ | M.PosSemidef} := by
  have hset : {M : Matrix n n ℂ | M.PosSemidef} =
      {M : Matrix n n ℂ | Mᴴ = M} ∩
        ⋂ x : n → ℂ, {M : Matrix n n ℂ | (0 : ℂ) ≤ star x ⬝ᵥ M *ᵥ x} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [hset]
  apply IsClosed.inter
  · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  · refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    change Continuous (fun M : Matrix n n ℂ => ∑ i, star (x i) * ∑ j, M i j * x j)
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_apply_apply i j).mul continuous_const
