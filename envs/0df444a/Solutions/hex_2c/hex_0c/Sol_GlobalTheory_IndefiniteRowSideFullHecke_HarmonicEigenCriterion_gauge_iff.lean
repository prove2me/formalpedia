-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.gauge_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:06.204807+00:00
-- url     : https://prove2.me/submissions/982d77a3-1af9-40dd-9012-18d21e4ee4d7

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard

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
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
namespace GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
theorem _root_.solution (B : FB R d O) (h : PS k 2 d) :
    BalancedFrameGauge.IsBalancedGauge k B h ↔ BiadditiveBalancedSeries.IsBiaddBalanced B k h :=
  ⟨fun H => ⟨H.ax0, H.ax1, H.ph1, H.ph2, H.ad⟩, fun H => ⟨H.ax0, H.ax1, H.add1, H.add2, H.bal⟩⟩
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
