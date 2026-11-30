-- Prove2me | solution 1 for WlocSk.NB.det_of_lowId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:07:21.965879+00:00
-- url     : https://prove2.me/submissions/756f2521-92cf-4124-829a-20e9924a4857

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {A : Matrix (Fin r) (Fin r) ℂ} (hA : LowId A) : A.det = 1 := by
  have ht : A.BlockTriangular id := fun i j hij => by
    have hij' : j < i := hij
    rw [hA i j hij'.le, if_neg (ne_of_gt hij')]
  rw [Matrix.det_of_upperTriangular ht]
  exact Finset.prod_eq_one fun a _ => by rw [hA a a le_rfl, if_pos rfl]
end WlocSk.NB
