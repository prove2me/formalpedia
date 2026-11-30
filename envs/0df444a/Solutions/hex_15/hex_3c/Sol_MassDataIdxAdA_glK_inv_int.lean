-- Prove2me | solution 1 for MassDataIdxAdA.glK_inv_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:40:32.660465+00:00
-- url     : https://prove2.me/submissions/e425c734-f482-4eaa-926c-7eac0ed6e308

import Definitions.hex_ff.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGlOfLeftInv
import Definitions.hex_f7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrAIntReindex
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
import Theorems.hex_75.hex_b8.Thm_MassDataIdxAdA_glK_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxAdA
open Matrix
variable {K : Type*} [Field K] (O : ValuationSubring K) {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace MassDataIdxAdA
theorem _root_.solution (c : GL ι O) (i j : ι) : (((glK O c)⁻¹ : GL ι K) : Matrix ι ι K) i j ∈ O := by
  rw [glK_inv]; exact (((c⁻¹ : GL ι O) : Matrix ι ι O) i j).2
end MassDataIdxAdA
