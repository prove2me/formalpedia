-- Prove2me | solution 2 for WlocSk.NB.cF_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T14:20:21.546567+00:00
-- url     : https://prove2.me/submissions/7129169d-0def-4aab-a3ff-11590ee44303

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_82.hex_bf.Thm_WlocSk_NB_cA_psi
import Theorems.hex_9e.hex_a9.Thm_WlocSk_NB_adj_eq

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
theorem _root_.solution {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : cF (psiC g) = bF g := by
  unfold cF
  rw [cA_psi hc, adj_eq hc hu, Matrix.conjTranspose_conjTranspose]
end WlocSk.NB
