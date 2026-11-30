-- Prove2me | solution 1 for GlobalTheory.FormalPoint.map_mul_fstG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:11:25.041847+00:00
-- url     : https://prove2.me/submissions/41a14024-3654-4fd9-bcb7-a2232be03fea

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
omit [IsDomain R] [IsCommMonObj G]
namespace GlobalTheory.FormalPoint
theorem _root_.solution {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (a b : Z ⟶ thickObj R I e G) :
    (Over.map (thick R I e)).map (a * b) ≫ fstG I e G =
      ((Over.map (thick R I e)).map a ≫ fstG I e G) * ((Over.map (thick R I e)).map b ≫ fstG I e G) :=
  Over.OverMorphism.ext (TorusToProper.mul_left_fst (thick R I e) G (a := Z.hom) (c := Z.hom ≫ thick R I e) a b
    ((Over.map (thick R I e)).map a ≫ fstG I e G) ((Over.map (thick R I e)).map b ≫ fstG I e G) rfl rfl)
end GlobalTheory.FormalPoint
