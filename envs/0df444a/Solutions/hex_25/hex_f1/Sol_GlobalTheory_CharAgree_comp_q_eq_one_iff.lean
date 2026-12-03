-- Prove2me | solution 1 for GlobalTheory.CharAgree.comp_q_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:12:01.587818+00:00
-- url     : https://prove2.me/submissions/2a0d4a29-5bc6-4924-a6b7-6912185ba44b

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_a5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreAbelianPartIso
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_03.hex_f4.Thm_GlobalTheory_UnitValue_eSec_pullback_fst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.CharAgree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.CharAgree
theorem _root_.solution (g : GtCoord I D e G)
    {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} (a : Z ⟶ thickObj R I e G) :
    a ≫ g.q = toUnit _ ≫ η[thickObj R I e D.P.A] ↔
      a.left ≫ g.pG.left = a.left ≫ (fstG I e G).left ≫ G.hom ≫ eSec D.P.A := by
  have h1 : (a ≫ g.q).left ≫ pullback.fst D.P.A.hom (thick R I e) = a.left ≫ g.pG.left :=
    Category.assoc _ _ _
  have h2 : (toUnit Z ≫ η[thickObj R I e D.P.A]).left ≫ pullback.fst D.P.A.hom (thick R I e) =
      a.left ≫ (fstG I e G).left ≫ G.hom ≫ eSec D.P.A := by
    have k1 := UnitValue.eSec_pullback_fst (thick R I e) D.P.A
    have k2 : (toUnit Z).left = a.left ≫ pullback.snd G.hom (thick R I e) :=
      ((Category.comp_id _).symm.trans (Over.w (toUnit Z))).trans (Over.w a).symm
    have k3 : pullback.fst G.hom (thick R I e) ≫ G.hom =
        pullback.snd G.hom (thick R I e) ≫ thick R I e := pullback.condition
    refine (Category.assoc _ _ _).trans ((congrArg ((toUnit Z).left ≫ ·) k1).trans ?_)
    refine (congrArg (· ≫ thick R I e ≫ eSec D.P.A) k2).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (a.left ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ eSec D.P.A) k3.symm).trans (Category.assoc _ _ _)
  refine ⟨fun h => h1.symm.trans ((congrArg (fun φ => φ.left ≫ _) h).trans h2), fun h => ?_⟩
  refine Over.OverMorphism.ext (pullback.hom_ext (h1.trans (h.trans h2.symm)) ?_)
  exact (Over.w _).trans (Over.w _).symm
end GlobalTheory.CharAgree
