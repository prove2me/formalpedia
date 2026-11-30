-- Prove2me | solution 1 for WlocSk.AK.ak_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:54:36.753845+00:00
-- url     : https://prove2.me/submissions/05c5777b-825e-4431-a4e2-261406d1f9e6

import Definitions.hex_76.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_RepresentationContinuous
import Definitions.hex_73.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_AKindR
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f8.hex_e4.Thm_WlocSk_PtD_nilradical_half_sum_nonneg
import Theorems.hex_52.hex_67.Thm_WlocSk_PtD_opn_inv_le
import Theorems.hex_4b.hex_01.Thm_WlocSk_PtD_opn_mul
import Theorems.hex_64.hex_9e.Thm_WlocSk_PtD_opn_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.AK
open WlocSk WlocSk.PtD Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
namespace WlocSk.AK
theorem _root_.solution {g : Mat k r} (hg : g ∈ Gr k r) :
    1 ≤ opn (Hpk k r) ^ N1H k r * opn g ^ N1H k r := by
  have h1 : opn (1 : Mat k r) ≤ opn g⁻¹ * opn g := by
    rw [← Matrix.nonsing_inv_mul _ (gr_isUnit hg)]; exact opn_mul _ _
  have h2 := opn_inv_le hg
  have hone : opn (1 : Mat k r) = 1 := by unfold opn; rw [map_one]; exact norm_one
  rw [hone] at h1
  have h0 := opn_nonneg g
  have hH := opn_nonneg (Hpk k r)
  have h4 : 1 ≤ (opn (Hpk k r) * opn g) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2 h0
    nlinarith
  have h3 : 1 ≤ opn (Hpk k r) * opn g := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_one₀ (mul_nonneg hH h0) hlt two_ne_zero
    linarith
  rw [← Real.mul_rpow hH h0]
  exact Real.one_le_rpow h3 nilradical_half_sum_nonneg
end WlocSk.AK
