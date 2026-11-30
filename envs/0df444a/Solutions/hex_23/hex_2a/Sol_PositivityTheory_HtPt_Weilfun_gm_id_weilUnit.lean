-- Prove2me | solution 1 for PositivityTheory.HtPt.Weilfun.gm_id_weilUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:10:59.963028+00:00
-- url     : https://prove2.me/submissions/c845f819-423d-4bfe-b344-b651016b7e9b

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Theorems.hex_12.hex_4c.Thm_PositivityTheory_HtPt_Weilfun_gm_weilUnit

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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilfun
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
namespace PositivityTheory.HtPt.Weilfun
theorem _root_.solution (c : CubicalStr G L) (N : ℕ) {T : Over S} {x y : T ⟶ G} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (z : T.left) {J} (hJ : Good L.L z J) :
    gm (𝟙 T.left) z ⊤ (weilUnit c N T x y hx hy) = wq (cubV c z J) N x y := by
  have := gm_weilUnit c N hx hy (𝟙 T) z hJ
  rwa [Category.id_comp, Category.id_comp] at this
end PositivityTheory.HtPt.Weilfun
