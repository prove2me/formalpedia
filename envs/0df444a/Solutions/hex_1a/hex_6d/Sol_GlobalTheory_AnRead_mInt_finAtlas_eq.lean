-- Prove2me | solution 1 for GlobalTheory.AnRead.mInt_finAtlas_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:30:20.052065+00:00
-- url     : https://prove2.me/submissions/13ce6cc0-cd83-4270-ae8f-892b9dbf93e4

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Theorems.hex_5c.hex_a8.Thm_GlobalTheory_AnRead_finAtlas_compatible
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c9.hex_b6.Thm_ReciprocityTheory_AnForm_M_mIntAtlasIndep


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
open ReciprocityTheory.L2DbarEstimates (V leviV)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
open GlobalTheory
open CxPts
open FinChart
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.AnRead
variable (R R' : AnRead p σ D) {S : Set (CxPts p σ)}
variable [CompactSpace (CxPts p σ)]
namespace GlobalTheory.AnRead
theorem _root_.solution [T2Space (CxPts p σ)] {Φ : Fin D → LocPot (CxPts p σ)}
    (hΦ : ∀ i, IsPotential R.finAtlas (Φ i)) {g : CxPts p σ → ℝ} (hg : MIntegrable R.finAtlas Φ g) :
    MIntegrable R'.finAtlas Φ g ∧ mInt R.finAtlas Φ g = mInt R'.finAtlas Φ g :=
  mIntAtlasIndep _ _ (R.finAtlas_compatible R') Φ hΦ g hg
end GlobalTheory.AnRead
