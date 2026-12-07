-- Prove2me | solution 2 for BookProof.HermiteBand.g1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:57:15.588012+00:00
-- url     : https://prove2.me/submissions/2bbff727-170a-44c7-9e8e-28700875750e

-- Generated from ChapterHermiteBandCalculus.lean — theorem BookProof.HermiteBand.g1_nonneg
import Mathlib
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
open BookProof.HermiteBand







noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis

variable {d : ℕ}
theorem solution (n : ℕ) : 0 ≤ g1 n := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
