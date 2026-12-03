-- Prove2me | solution 1 for PositivityTheory.Xgp.W.PenFrame.ker_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T23:02:47.257312+00:00
-- url     : https://prove2.me/submissions/3cfe9479-da95-496f-940a-8a082904536b

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_d9.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagFormDiv
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Theorems.hex_42.hex_0f.Thm_PositivityTheory_Xgp_W_ker_plane_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg2
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable (y : (Σ k, ι k) → Φ) (k₀ : K) (A B : ι k₀ → Φ)
variable {y k₀ B}
namespace PositivityTheory.Xgp.W
namespace PenFrame
theorem _root_.solution {cf : Φ} {e : K → ℤ} {z : (Σ k, ι k) → L} {c : ∀ k, ι k} (Fr : PenFrame y k₀ B cf e z c) :
    RingHom.ker (planeMap y k₀ (fun m => y ⟨k₀, m⟩) B) = RingHom.ker (planeMap y k₀ Fr.p Fr.r) := by
  have h1 := Fr.ε_ne
  have h2 := Fr.γ_ne
  refine le_antisymm (ker_plane_le _ _ _ _ Fr.ε 0 Fr.δ Fr.γ (fun m => ?_) fun m => ?_)
    (ker_plane_le _ _ _ _ Fr.ε⁻¹ 0 (-(Fr.δ / (Fr.γ * Fr.ε))) Fr.γ⁻¹ (fun m => ?_) fun m => ?_)
  · rw [Fr.p_eq]; ring
  · rw [Fr.r_eq]; ring
  · rw [Fr.p_eq]; field_simp; ring
  · rw [Fr.p_eq, Fr.r_eq]; field_simp; ring
end PenFrame
end PositivityTheory.Xgp.W
