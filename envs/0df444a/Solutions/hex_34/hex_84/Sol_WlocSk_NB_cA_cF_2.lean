-- Prove2me | solution 2 for WlocSk.NB.cA_cF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:20:07.18104+00:00
-- url     : https://prove2.me/submissions/9edf2580-9781-4473-b144-b39ef8616485

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_05.hex_65.Thm_WlocSk_NB_lowId_cA
import Theorems.hex_1b.hex_14.Thm_WlocSk_NB_det_of_lowId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
namespace WlocSk.NB
theorem _root_.solution (x : CI k r → ℂ) : (cA x)ᴴ * cF x = 1 := by
  unfold cF
  rw [← Matrix.conjTranspose_mul, Matrix.adjugate_mul, det_of_lowId (lowId_cA x), one_smul,
    Matrix.conjTranspose_one]
end WlocSk.NB
