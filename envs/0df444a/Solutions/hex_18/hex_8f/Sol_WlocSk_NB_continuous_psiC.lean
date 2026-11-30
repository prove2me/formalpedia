-- Prove2me | solution 1 for WlocSk.NB.continuous_psiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:55:40.429608+00:00
-- url     : https://prove2.me/submissions/97a69fbb-b541-4d6b-9bb1-82376e6dfb60

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_7f.hex_3f.Thm_WlocSk_NB_continuous_mof
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub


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
theorem _root_.solution : Continuous (psiC (k := k) (r := r)) := by
  refine continuous_pi fun i => ?_
  rcases i with p | q | p
  · exact continuous_id.matrix_elem (eI k r p.1.1) (eI k r p.1.2)
  · exact continuous_id.matrix_elem (eI k r q.1) (wI k r q.2)
  · show Continuous fun g : Mx k r => (mof g p.1.1 p.1.2 - star (mof g p.1.2 p.1.1)) / 2
    exact ((continuous_mof.matrix_elem _ _).sub (continuous_mof.matrix_elem _ _).star).div_const _
end WlocSk.NB
