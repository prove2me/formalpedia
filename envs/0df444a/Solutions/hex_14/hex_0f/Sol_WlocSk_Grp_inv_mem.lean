-- Prove2me | solution 1 for WlocSk.Grp.inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:31:52.267373+00:00
-- url     : https://prove2.me/submissions/33874d13-ac3e-4bf7-bbb8-a407290d1e91

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_c0.hex_26.Thm_WlocSk_Grp_one_mem
import Theorems.hex_75.hex_34.Thm_WlocSk_Grp_of_mul_mem
import Theorems.hex_1a.hex_c9.Thm_WlocSk_Grp_mul_inv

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
theorem _root_.solution {g : Mat k r} (hg : g ∈ Gr k r) : g⁻¹ ∈ Gr k r := by
  apply of_mul_mem hg
  rw [mul_inv hg]; exact one_mem
end WlocSk.Grp
