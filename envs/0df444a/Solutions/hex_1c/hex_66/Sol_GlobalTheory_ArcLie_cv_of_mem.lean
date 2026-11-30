-- Prove2me | solution 1 for GlobalTheory.ArcLie.cv_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:36:09.080948+00:00
-- url     : https://prove2.me/submissions/2a18acad-6a3f-46b7-b2e5-2a37936335a0

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_87.hex_ba.Thm_GlobalTheory_ArcLie_high_iff
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_Conv_mem_convLaurent_iff_halfRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open Filter GlobalTheory.Conv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped LaurentSeries
variable {Ω : Type} (p : Ω → ℂ)
variable {p}
namespace GlobalTheory.ArcLie
theorem _root_.solution {s : ℂ⸨X⸩} (hs : s ∈ convLaurent) : Cv p s (fun ω => lsum s (eTwoPi (p ω))) := by
  obtain ⟨T, hT⟩ := mem_convLaurent_iff_halfRing.1 hs
  exact high_iff.2 ⟨T, fun ω hω => (hT _ hω).hasSum⟩
end GlobalTheory.ArcLie
