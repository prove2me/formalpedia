-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.genOf_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:35:08.166818+00:00
-- url     : https://prove2.me/submissions/f8028aa4-f70d-4c97-aab1-dc7064d7ee32

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) {T : Over S}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (T : Over S) : GenOf L.L fun _ _ h => h (1 : T ⟶ A).left := by
  refine ⟨PUnit, inferInstance, fun _ => (toUnit T).left ≫ eSec A, fun _ => 1,
    LB.pullGen L.L _ _ L.rig (toUnit T).left, pullGen_isGen L.L _ _ L.rig L.rigGen (toUnit T).left,
    fun U _ h => ?_⟩
  simp only [Fintype.prod_unique, zpow_one]
  rfl
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
