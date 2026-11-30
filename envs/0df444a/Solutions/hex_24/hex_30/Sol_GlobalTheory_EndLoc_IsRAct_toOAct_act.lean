-- Prove2me | solution 1 for GlobalTheory.EndLoc.IsRAct.toOAct_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:09:45.822176+00:00
-- url     : https://prove2.me/submissions/e1f9fc49-ac07-449c-8e1a-bea4a1ae1d4b

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc
variable {S : Scheme.{0}} {O : Type} [Ring O]
attribute [instance] ActRep.grp
namespace GlobalTheory.EndLoc
namespace IsRAct
theorem _root_.solution {O : Type} [CommRing O] {A : Over S} [GrpObj A] {act : O → (A ⟶ A)}
    (h : IsRAct A act) : h.toOAct.act = act := rfl
end IsRAct
end GlobalTheory.EndLoc
