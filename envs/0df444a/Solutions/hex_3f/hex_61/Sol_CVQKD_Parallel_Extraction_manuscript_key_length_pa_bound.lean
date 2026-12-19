-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.manuscript_key_length_pa_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:23.265284+00:00
-- url     : https://prove2.me/submissions/47a073d5-a9cf-4101-8d93-220a6ba1577a

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Theorems.hex_93.hex_11.Thm_CVQKD_Parallel_Extraction_key_length_pa_bound
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section

/-! Approximation, removed-positive-branch cost, and conditional extraction.
No statement here establishes the pre-hashing premises for reconciliation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (ell n m rver : ℕ) (cdf b0 εPA : ℝ)
    (hcdf : 0 < cdf) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b0 - Real.logb 2 cdf - (m : ℝ) - (rver : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell *
      ((cdf * (2 : ℝ) ^ b0) * (2 : ℝ) ^ (m + rver) / (2 : ℝ) ^ (2 * n))) ≤ εPA / 2 := by
  apply key_length_pa_bound ell m rver (cdf * (2 : ℝ) ^ b0) ((2 : ℝ) ^ (2 * n)) εPA
    (by positivity) (by positivity) hε
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    Real.logb_mul hcdf.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
  push_cast
  linarith
