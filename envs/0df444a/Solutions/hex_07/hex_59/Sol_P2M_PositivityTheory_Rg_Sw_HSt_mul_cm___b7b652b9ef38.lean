-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_HSt_mul_cm___b7b652b9ef38
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:21:25.455463+00:00
-- url     : https://prove2.me/submissions/8ee045be-bee6-4641-aa06-14e05d3e6220

import Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_9e.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CmiMulCm
import Theorems.hex_48.hex_7f.Thm_P2M_RH_P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71_8adaf02033aba62b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
theorem solution (x : M2 n) : (x * Cm n).toBlocks₁₁ = Complex.I • x.toBlocks₁₁ + x.toBlocks₁₂ := by
  simp [toBlocks₁₁_mul', Cm, Matrix.mul_smul]
