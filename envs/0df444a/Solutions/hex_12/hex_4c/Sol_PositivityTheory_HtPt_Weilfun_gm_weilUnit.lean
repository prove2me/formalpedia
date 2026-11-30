-- Prove2me | solution 1 for PositivityTheory.HtPt.Weilfun.gm_weilUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:16.425931+00:00
-- url     : https://prove2.me/submissions/cd459d21-1ef3-4741-b90e-ef88e2acae51

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore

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
    {T' : Over S} (ρ : T' ⟶ T) (z : T'.left) {J} (hJ : Good L.L z J) :
    gm ρ.left z ⊤ (weilUnit c N T x y hx hy) = wq (cubV c z J) N (ρ ≫ x) (ρ ≫ y) :=
  (exists_weilUnit c N x y hx hy).choose_spec T' ρ z J hJ
end PositivityTheory.HtPt.Weilfun
