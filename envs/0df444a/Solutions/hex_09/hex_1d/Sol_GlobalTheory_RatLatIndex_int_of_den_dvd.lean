-- Prove2me | solution 1 for GlobalTheory.RatLatIndex.int_of_den_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:33:04.109433+00:00
-- url     : https://prove2.me/submissions/13eb68ff-0f14-4f53-abfe-3b9d865d52bf

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Definitions.hex_fc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcCompHolomorphic
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_9f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIndexPreservedByAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
open GlobalTheory GlobalTheory.RatLatIndex
open Module
namespace GlobalTheory.RatLatIndex
theorem _root_.solution (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ k : ℤ, (N : ℝ) * (q : ℝ) = k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * q.num, ?_⟩
  have : (N : ℚ) * q = ((c * q.num : ℤ) : ℚ) := by
    rw [hc]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  have h2 := congrArg (fun t : ℚ => (t : ℝ)) this
  push_cast at h2 ⊢
  exact h2
end GlobalTheory.RatLatIndex
