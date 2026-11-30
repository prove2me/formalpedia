-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.cc_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:19:06.199385+00:00
-- url     : https://prove2.me/submissions/061a0063-38c2-4d41-ad47-e29788d2e3f7

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
import Theorems.hex_80.hex_c7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_cc_ev
import Theorems.hex_02.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_cc_of_ax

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
omit [Algebra ℚ k]
namespace GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
theorem _root_.solution (B : FB R d O) {h : PS k 2 d} (h0 : ev (n := 1) ![0, pt k d 0] h = 0) (w0 : O) {n : ℕ}
    (b : Fin n) : constantCoeff (ev (n := n) ![pt k d b, comp1 (B.actK k w0) (pt k d b)] h) = 0 := by
  have hc : ∀ i, constantCoeff (comp1 (B.actK k w0) (pt k d b) i) = 0 := fun i => by
    have := cc_ev (a := (![pt k d b] : Fin 1 → Pt k n d))
      (fun j i => by fin_cases j; simp [pt]) (B.actK k w0 i)
    rw [comp1, this, FB.actK, constantCoeff_map, B.A.const, map_zero]
  have := cc_ev (a := (![pt k d b, comp1 (B.actK k w0) (pt k d b)] : Fin 2 → Pt k n d))
    (fun j i => by
      fin_cases j
      · simp [pt]
      · exact hc i) h
  rw [this, cc_of_ax k h0]
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
