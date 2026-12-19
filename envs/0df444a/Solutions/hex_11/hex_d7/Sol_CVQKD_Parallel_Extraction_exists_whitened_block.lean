-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.exists_whitened_block
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:06.402802+00:00
-- url     : https://prove2.me/submissions/082e1aab-29e2-438d-8ca2-ced6b7ae4a30

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Theorems.hex_f5.hex_54.Thm_CVQKD_exists_sqrt_contraction

noncomputable section

/-! Finite singularity-safe whitening and the weighted Schatten estimate.
There are no inverses in this construction. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem solution (A S : Matrix I I ℂ) (hA : 0 ≤ A) (hAS : A ≤ S) :
    ∃ B : HermitianMat I ℂ, 0 ≤ B ∧ B.mat ≤ CFC.sqrt S ∧
      fourthRoot S * B.mat * fourthRoot S = A := by
  obtain ⟨L, hL, hfac⟩ := CVQKD.exists_sqrt_contraction A S hA hAS
  let R := fourthRoot S
  have hR : 0 ≤ R := fourthRoot_nonneg S
  have hRstar : star R = R := hR.isSelfAdjoint.star_eq
  have hC : 0 ≤ star L * L := star_mul_self_nonneg L
  have hB : 0 ≤ R * (star L * L) * R := by
    simpa only [hRstar] using star_left_conjugate_nonneg hC R
  let B : HermitianMat I ℂ := ⟨R * (star L * L) * R, hB.isSelfAdjoint⟩
  refine ⟨B, hB, ?_, ?_⟩
  · have hm := star_left_conjugate_le_conjugate hL R
    change R * (star L * L) * R ≤ CFC.sqrt S
    calc
      _ ≤ R * R := by simpa only [hRstar, mul_one] using hm
      _ = _ := fourthRoot_sq S
  · have hfacstar := congrArg star hfac
    rw [star_mul, (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq] at hfacstar
    change R * (R * (star L * L) * R) * R = A
    calc
      _ = (R * R) * (star L * L) * (R * R) := by noncomm_ring
      _ = (CFC.sqrt S * star L) * (L * CFC.sqrt S) := by
        change (fourthRoot S * fourthRoot S) * _ * (fourthRoot S * fourthRoot S) = _
        rw [fourthRoot_sq]
        noncomm_ring
      _ = A := by rw [hfacstar, hfac, CFC.sqrt_mul_sqrt_self A hA]
