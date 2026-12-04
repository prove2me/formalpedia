-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_PullbackComparison_resG_appLE_0b2108bba03f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:43:05.884778+00:00
-- url     : https://prove2.me/submissions/0c62a526-c4dd-44b5-8501-16ef06b874d5

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
open ChowFormHeightComparison₂.CF.PullbackComparison
variable {Y Z : Scheme.{0}} (i : Y ⟶ Z)
namespace ChowFormHeightComparison₂.CF.PullbackComparison
theorem _root_.solution {U : Z.Opens} {V V' : Y.Opens} (e : V ≤ i ⁻¹ᵁ U) (h : V' ≤ V) (a : Γ(Z, U)) :
    resG Y h ((i.appLE U V e).hom a) = (i.appLE U V' (h.trans e)).hom a := by
  rw [← Scheme.Hom.appLE_map i e (homOfLE h).op]
  rfl
end ChowFormHeightComparison₂.CF.PullbackComparison
