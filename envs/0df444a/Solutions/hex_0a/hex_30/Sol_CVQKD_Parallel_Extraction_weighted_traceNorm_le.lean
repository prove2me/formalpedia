-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.weighted_traceNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:11.576696+00:00
-- url     : https://prove2.me/submissions/0ef7b4f6-d97f-43e4-a979-4ba6468a79c5

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Theorems.hex_b4.hex_e9.Thm_Matrix_weighted_traceNorm_le_pure

noncomputable section

/-! Finite singularity-safe whitening and the weighted Schatten estimate.
There are no inverses in this construction. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem solution (S : Matrix I I ℂ) (hS : 0 ≤ S) (X : HermitianMat I ℂ) :
    (fourthRoot S * X.mat * fourthRoot S).traceNorm ≤
      Real.sqrt S.trace.re * ‖X‖ := by
  simpa only [fourthRoot_four hS] using
    Matrix.weighted_traceNorm_le_pure (fourthRoot S) (Matrix.nonneg_iff_posSemidef.mp (fourthRoot_nonneg S)) X
