-- Prove2me | solution 1 for GlobalTheory.AbelianLetters.top_le_wchart_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:19:38.790227+00:00
-- url     : https://prove2.me/submissions/6307d23b-1e56-4111-9d7a-9218ed4814a4

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Theorems.hex_63.hex_24.Thm_GlobalTheory_AbelianLetters_top_le_wchart_iff
import Theorems.hex_9e.hex_34.Thm_P2M_GlobalTheory_AbelianLetters_gt_T_pull_4df19b5e8a51

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbelianLetters
variable {R : Type} [CommRing R] [IsDomain R] {D : Out.DegPre R}
namespace GlobalTheory.AbelianLetters
theorem _root_.solution {T T' : Over (Sp R)} {b : T ⟶ D.P.A} {b' : T' ⟶ D.P.A} {h : T'.left ⟶ T.left}
    (e : b'.left = h ≫ b.left) (χ : D.X) (j : Fin 4 → D.P.L.ι) :
    ⊤ ≤ LB.wchart D.P.L (Out.DegPre.gtφT D T' b' χ) j ↔ ⊤ ≤ h ⁻¹ᵁ LB.wchart D.P.L (Out.DegPre.gtφT D T b χ) j := by
  rw [gtφT_pull e, top_le_wchart_iff]
end GlobalTheory.AbelianLetters
