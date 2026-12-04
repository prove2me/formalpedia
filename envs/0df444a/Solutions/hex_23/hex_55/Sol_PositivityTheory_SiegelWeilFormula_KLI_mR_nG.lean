-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.mR_nG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:38:32.261265+00:00
-- url     : https://prove2.me/submissions/2c2c179f-bd7b-4a60-9ad3-1aa9dac685bd

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution {b : Matrix (Fin n) (Fin n) ℂ} (hb : bᴴ = b) : mR (nG b) = nU b := by
  unfold nG; rw [dif_pos hb]; rfl
end PositivityTheory.SiegelWeilFormula.KLI
