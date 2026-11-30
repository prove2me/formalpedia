-- Prove2me | solution 1 for SpherePacking.isometricPackingKernel_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:36.020426+00:00
-- url     : https://prove2.me/submissions/5bde00ca-a018-4b32-a1a1-586136f3ae76

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
import Theorems.hex_ee.hex_32.Thm_SpherePacking_isometric_mixed_kernel_diag

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
open SpherePacking
noncomputable section
set_option autoImplicit false
open Filter
open scoped BigOperators InnerProductSpace
namespace SpherePacking
theorem _root_.solution
    {n k L : ℕ}
    (f : Euclidean n →
      CertificateFibre n k →ₗᵢ[ℝ] CertificateAmbient n k L)
    (x : Euclidean n) :
    isometricPackingKernel f x x =
      (Gegenbauer.fibreDimension n k : ℝ) := by
  simpa [isometricPackingKernel, finrank_euclideanSpace_fin] using
    isometric_mixed_kernel_diag
      (certificateAmbientBasis n k L)
      (certificateFibreBasis n k) f x
end SpherePacking
