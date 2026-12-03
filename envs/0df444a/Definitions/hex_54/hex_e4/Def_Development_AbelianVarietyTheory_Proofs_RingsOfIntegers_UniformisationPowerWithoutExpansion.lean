-- Prove2me | Definitions.hex_54.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UniformisationPowerWithoutExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UniformisationPowerWithoutExpansion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:02:19.369153+00:00
-- url     : https://prove2.me/theorems/54e4dbc3-0ba0-5510-a763-20da50de769d
-- title:
--   Uniformisation Power Without Expansion
-- statement:
--   Definitions and structural lemmas for Uniformisation Power Without Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/UniformisationPowerWithoutExpansion.lean

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_22.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvenAlong
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CubBoxVal
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SquareRes
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GmCharPow
import Definitions.hex_20.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsoOfIsPowGrp
import Definitions.hex_09.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxIso
import Definitions.hex_8d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymBox
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LcgLinCombEqProd
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullGenBoxGen
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothIsMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.PowUnif
section Level
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig GlobalTheory.WCub
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {j : ℕ} {D D' : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
variable (pD : IsPowDeg D'.toPre D.toPre j) (pG : IsPowGrp G' G j) (U : UnifPre I D A G)
    (e : ℕ) (g' : GtCoord I D'.toPre e G')
    (hq : ∀ i, g'.pG.left ≫ (pD.pw.pr i).left = rhoE I pG e i ≫ (U.gt e).pG.left)
    (w' : LB.Iso ((boxLB U.LG.L pG.pr).pull (fstG I e G').left) (D'.toPre.P.L.pull g'.pG.left))
    (Q : BoxSquare (T := (thickObj R I e G).left) (T' := (thickObj R I e G').left) pD.w (U.w e) w' (rhoE I pG e))
include hq Q
end Level
end GlobalTheory.PowUnif


