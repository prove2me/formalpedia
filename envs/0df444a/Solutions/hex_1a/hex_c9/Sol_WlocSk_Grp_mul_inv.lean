-- Prove2me | solution 1 for WlocSk.Grp.mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:52.270136+00:00
-- url     : https://prove2.me/submissions/4b5342d6-fac2-45df-99eb-4e667a73f755

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_16.hex_0d.Thm_WlocSk_Grp_inv_left
import Theorems.hex_e9.hex_e6.Thm_WlocSk_Grp_inv_eq
import Theorems.hex_95.hex_56.Thm_Formalism_FourierDecayAlt_P_B2x2_inv_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
open WlocSk.Grp
variable {k r : ℕ}
namespace WlocSk.Grp
theorem _root_.solution {g : Mat k r} (hg : g ∈ Gr k r) : g * g⁻¹ = 1 := by
  rw [inv_eq hg]; exact mul_eq_one_comm.mp (inv_left hg)
end WlocSk.Grp
