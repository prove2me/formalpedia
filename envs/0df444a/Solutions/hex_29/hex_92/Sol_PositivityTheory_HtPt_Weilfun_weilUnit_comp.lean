-- Prove2me | solution 1 for PositivityTheory.HtPt.Weilfun.weilUnit_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:23.869504+00:00
-- url     : https://prove2.me/submissions/14b464ad-5523-47c7-adab-5687f18f4429

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Theorems.hex_cf.hex_1e.Thm_P2M_PositivityTheory_HtPt_Weilfun_weilUnit_comp__0af2fe1df059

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
theorem _root_.solution (c : CubicalStr G L) (N : ℕ) {T T' : Over S} (r : T' ⟶ T) {x y : T ⟶ G} (hx : x ^ N = 1)
    (hy : y ^ N = 1) (hx' : (r ≫ x) ^ N = 1) (hy' : (r ≫ y) ^ N = 1) :
    (weilUnit c N T' (r ≫ x) (r ≫ y) hx' hy').val = r.left.appTop.hom (weilUnit c N T x y hx hy).val :=
  congrArg Units.val (weilUnit_comp' c N r hx hy hx' hy')
end PositivityTheory.HtPt.Weilfun
