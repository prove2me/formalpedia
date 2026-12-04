-- Prove2me | solution 2 for PositivityTheory.HtPt.Ca.rhoH_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:32:12.430776+00:00
-- url     : https://prove2.me/submissions/c7f30188-e511-4e30-9e6e-6b87a8fb0b93

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_db.hex_35.Thm_PositivityTheory_HtPt_Ca_bil_ad_add
import Theorems.hex_c7.hex_1f.Thm_PositivityTheory_HtPt_Ca_rho_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution (B : FB R d O) (a b : O) : rhoH B (a + b) = rhoH B a + rhoH B b := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  refine Prod.ext ?_ ?_
  · simp [rhoH, rho_add, Matrix.add_mulVec]
  · simp [rhoH, rho_add, star_add, bil_ad_add, Matrix.transpose_add, Matrix.add_mulVec]
    abel
end PositivityTheory.HtPt.Ca
