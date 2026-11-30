-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.balancedFrameValue_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:07:17.274739+00:00
-- url     : https://prove2.me/submissions/c3ceba06-c579-4555-ac93-222c376790a6

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
import Theorems.hex_3b.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_card_iff
import Theorems.hex_d7.hex_19.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_fixed_iff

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
namespace GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
theorem _root_.solution : BalancedFrameGauge.BalancedFrameValue ↔ BiadditiveBalancedSeries.BiaddBalancedValue := by
  constructor
  · intro H E _ _ _ _ hs k _ _ hk R _ _ d B w0 hw r
    exact (fixed_iff E k R d B w0 r).1 (H E hs k (card_iff.2 hk) R d B w0 hw r)
  · intro H E _ _ _ _ hs k _ _ hk R _ _ d B w0 hw r
    exact (fixed_iff E k R d B w0 r).2 (H E hs k (card_iff.1 hk) R d B w0 hw r)
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
