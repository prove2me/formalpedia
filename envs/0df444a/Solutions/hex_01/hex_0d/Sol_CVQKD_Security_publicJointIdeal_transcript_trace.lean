-- Prove2me | solution 1 for CVQKD.Security.publicJointIdeal_transcript_trace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:10.346608+00:00
-- url     : https://prove2.me/submissions/3c4dac0c-e984-4388-889d-a12df0123e40

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Theorems.hex_47.hex_64.Thm_CVQKD_Security_publicJointIdealBlocks_assembled

noncomputable section

/-! Positivity, actual retained marginals and exact total mass for the literal
joint-key/abort state. These establish that the distance endpoint compares
physical subnormalised states and that no abort mass is silently discarded. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution {C : Type*} [Fintype C]
    (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → C → HermitianTC E) :
    realTrace (diagonalAssembly (fun jc : (F × (K × K)) × C =>
      publicJointIdealBlocks p h (fun zz => ρ zz jc.2) jc.1)) =
      realTrace (publicJointIdeal p h (fun zz => diagonalAssembly (ρ zz))) := by
  simp only [publicJointIdeal, publicJointIdealBlocks_assembled,
    diagonalAssembly_trace, Fintype.sum_prod_type]
