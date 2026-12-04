-- Prove2me | solution 1 for GlobalTheory.AlgChart.exists_mem_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:46:31.593417+00:00
-- url     : https://prove2.me/submissions/9f9ee0d2-f406-4253-b71f-cca60cdc9f22

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_9b.hex_52.Thm_GlobalTheory_AlgChart_exists_of_etale
import Theorems.hex_7a.hex_b7.Thm_GlobalTheory_AlgChart_exists_etale_coords
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open CxPts
open GlobalTheory.AlgChart
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ} (c c' : AlgChart p σ D)
namespace GlobalTheory.AlgChart
theorem _root_.solution [SmoothOfRelativeDimension D p] (y : CxPts p σ) :
    ∃ c : AlgChart p σ D, y ∈ c.e.source := by
  obtain ⟨U, x, hU, hz, hx⟩ := exists_etale_coords (p := p) (D := D) (y.1 (IsLocalRing.closedPoint ℂ))
  obtain ⟨c, hc, -⟩ := exists_of_etale hU x hx (mem_ptsIn.2 hz)
  exact ⟨c, hc⟩
end GlobalTheory.AlgChart
