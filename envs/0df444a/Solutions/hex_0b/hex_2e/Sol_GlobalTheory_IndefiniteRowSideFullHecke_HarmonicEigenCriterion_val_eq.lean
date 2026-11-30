-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:32:40.636084+00:00
-- url     : https://prove2.me/submissions/0179f942-3baf-4ab6-9f6e-30a8fb42a265

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
import Theorems.hex_2b.hex_02.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_expS_smul_sum
import Theorems.hex_19.hex_be.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_cc_col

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
theorem _root_.solution (B : FB R d O) {h : PS k 2 d} (h0 : ev (n := 1) ![0, pt k d 0] h = 0) (w0 : O)
    (N : ℕ) {n : ℕ} (f : PS k n d) {ι : Type} [Fintype ι] (u : ι → Fin d → k)
    (P : MvPolynomial (ι × Fin n) k) :
    BalancedFrameGauge.valCols k B h w0 N f u P = BiadditiveBalancedSeries.frameVal B k h w0 N f u P := by
  unfold BalancedFrameGauge.valCols BiadditiveBalancedSeries.frameVal BalancedFrameGauge.quotCols BiadditiveBalancedSeries.colSum
  rw [expS_smul_sum _ (cc_col k B h0 w0)]
  rfl
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
