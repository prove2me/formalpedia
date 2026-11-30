-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.expS_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:22.639245+00:00
-- url     : https://prove2.me/submissions/3a5380cf-7eab-4791-98a5-33f70114ad86

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
import Theorems.hex_cf.hex_28.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedFrameGauge_expS_zero
import Theorems.hex_68.hex_3f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BiadditiveBalancedSeries_expS_zero
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_expS_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
variable {k : Type} [CommRing k] [Algebra ℚ k] {d n : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
theorem _root_.solution {ι : Type} (s : Finset ι) (g : ι → PS k n d) (hg : ∀ i, constantCoeff (g i) = 0) :
    FB.expS k (∑ i ∈ s, g i) = ∏ i ∈ s, FB.expS k (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BalancedFrameGauge.expS_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      WickVanishing.gt_expS_add _ _ (hg a) (by simp [map_sum, hg]), ih]
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
