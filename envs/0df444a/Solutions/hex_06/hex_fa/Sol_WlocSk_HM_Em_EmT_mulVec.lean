-- Prove2me | solution 1 for WlocSk.HM.Em_EmT_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:08:59.70813+00:00
-- url     : https://prove2.me/submissions/e01ebba3-1632-43af-9137-df99d971a574

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_3a.hex_c0.Thm_WlocSk_HM_wI_midx
import Theorems.hex_2b.hex_58.Thm_WlocSk_HM_mid_wI
import Theorems.hex_1c.hex_dc.Thm_WlocSk_HM_wI_inj
import Theorems.hex_23.hex_b1.Thm_WlocSk_HM_EmT_mulVec
import Theorems.hex_eb.hex_bf.Thm_Formalism_FourierDecayAlt_P_B2x3_EmT_mulVec
import Theorems.hex_b3.hex_5d.Thm_Formalism_FourierDecayAlt_P_B2x3_wI_inj
import Theorems.hex_12.hex_2c.Thm_Formalism_FourierDecayAlt_P_B2x3_wI_midx
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) : Em k r *ᵥ ((Em k r)ᵀ *ᵥ z) = z := by
  ext i
  by_cases hi : mid k r i
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (midx hi)]
    · rw [Em, if_pos (wI_midx hi).symm, one_mul, EmT_mulVec, wI_midx]
    · intro b _ hb
      rw [Em, if_neg, zero_mul]
      intro h
      apply hb
      apply wI_inj (r := r)
      rw [wI_midx hi, h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hz i (by omega)]
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro b _
    rw [Em, if_neg, zero_mul]
    intro h
    exact hi (h ▸ mid_wI b)
end WlocSk.HM
