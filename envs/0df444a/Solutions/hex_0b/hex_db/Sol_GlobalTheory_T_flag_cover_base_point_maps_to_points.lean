-- Prove2me | solution 1 for GlobalTheory.T.flag_cover_base_point_maps_to_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:06:54.732448+00:00
-- url     : https://prove2.me/submissions/8e4e9c51-d19d-49bd-a115-55c4a8f2e6af

import Mathlib
import Definitions.hex_f8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointMapsToPoints
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_0c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointMapsToPointsStatement
import Theorems.hex_0c.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_comp_v_mem_mcPts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M) (zb : (Σ k, baseIdx ι' M'.blk k) → ℂ), zb ∈ mcPts (mCoordIdeal M'.x) → zb ∘ Cv.v ∈ mcPts (mCoordIdeal M.x) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.CovGraph.comp_v_mem_mcPts | exact GlobalTheory.CompanionTheory.Ar.PB.CovGraph.comp_v_mem_mcPts | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.CovGraph.comp_v_mem_mcPts <;> assumption)
end _root_.GlobalTheory.T
