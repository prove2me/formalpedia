-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.cc_of_ax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:00.506949+00:00
-- url     : https://prove2.me/submissions/325e46de-afca-481d-a02b-f219fea83347

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
import Theorems.hex_80.hex_c7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_cc_ev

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
theorem _root_.solution {h : PS k 2 d} (h0 : ev (n := 1) ![0, pt k d 0] h = 0) : constantCoeff h = 0 := by
  have := cc_ev (a := (![0, pt k d 0] : Fin 2 → Pt k 1 d))
    (fun j i => by fin_cases j <;> simp [pt]) h
  rw [← this, h0, map_zero]
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
