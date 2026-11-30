-- Prove2me | solution 1 for GlobalTheory.ArcPoint.mem_sumRing_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:22:25.008066+00:00
-- url     : https://prove2.me/submissions/4efdb22d-3d72-4ba8-ba68-739bcf76f51b

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
import Theorems.hex_6d.hex_e8.Thm_GlobalTheory_Conv_sumsAt_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Conv GlobalTheory.Points
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.ArcPoint
theorem _root_.solution {w : ℂ} {s : ℂ⟦X⟧} {x : ℂ} :
    (HahnSeries.ofPowerSeries ℤ ℂ s, x) ∈ sumRing w ↔ SumsAt s w x := sumsAt_iff.symm
end GlobalTheory.ArcPoint
