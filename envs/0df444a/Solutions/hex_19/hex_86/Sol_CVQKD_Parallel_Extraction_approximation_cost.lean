-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.approximation_cost
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:16.723982+00:00
-- url     : https://prove2.me/submissions/7181d0d6-30f5-4971-b4af-15cfa627009f

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Theorems.hex_d7.hex_e8.Thm_CVQKD_Parallel_Extraction_secrecyDefect_approximation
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

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K)
    (ω W : Z → HermitianTC E) (d : ℝ)
    (hd : blockNorm (fun z => ω z - W z) ≤ d) :
    secrecyDefect p h ω ≤ secrecyDefect p h W + d :=
  (secrecyDefect_approximation p hp h ω W).trans (add_le_add le_rfl hd)
