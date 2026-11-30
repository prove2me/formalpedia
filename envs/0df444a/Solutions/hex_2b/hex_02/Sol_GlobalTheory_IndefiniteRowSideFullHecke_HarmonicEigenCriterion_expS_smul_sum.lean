-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.expS_smul_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:30.749027+00:00
-- url     : https://prove2.me/submissions/bef48013-d6fd-4fa2-b540-1597b6c3f898

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
import Theorems.hex_41.hex_d6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_expS_sum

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
theorem _root_.solution {ι : Type} [Fintype ι] (g : ι → PS k n d) (hg : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) : FB.expS k ((N : k) • ∑ i, g i) = ∏ i, FB.expS k (g i) ^ N := by
  have h : (N : k) • ∑ i, g i = ∑ _j : Fin N, ∑ i, g i := by
    rw [Nat.cast_smul_eq_nsmul]; simp
  rw [h, expS_sum _ _ (fun _ => by simp [map_sum, hg]), expS_sum _ _ hg, Finset.prod_pow]
  simp
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
