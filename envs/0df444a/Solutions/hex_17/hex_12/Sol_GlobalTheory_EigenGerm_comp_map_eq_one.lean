-- Prove2me | solution 1 for GlobalTheory.EigenGerm.comp_map_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:04:24.806362+00:00
-- url     : https://prove2.me/submissions/2c16e67a-1ada-4788-baa4-d5fb12dfe0b5

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Definitions.hex_a5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterEqWeilPairing
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGeStatement
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPointStatement
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLiftPointTranslationFieldPointStatement
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EigenEquationTranslationKernelGenericFibreStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivativeCongruenceGermIntegralTranslate
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB FGLaw ev pt Dof)
open GlobalTheory.FieldBaseChange (constVal constVal_specMap gs_scal)
open GlobalTheory.JetSer (fnVal IsSer1)
namespace GlobalTheory.EigenGerm
theorem _root_.solution {S S' : Scheme.{0}} (f : S' ⟶ S) {G : Over S} [GrpObj G] (a : G ⟶ G) {T : Over S'}
    (x : T ⟶ (Over.pullback f).obj G)
    (h : (x.left ≫ pullback.fst G.hom f) ≫ a.left = (x.left ≫ pullback.fst G.hom f) ≫ (1 : G ⟶ G).left) :
    x ≫ (Over.pullback f).map a = 1 := by
  let P := pushHom (isGrpPullback_pullback G f) T
  have e : P (x ≫ (Over.pullback f).map a) = P 1 := by
    rw [map_one, ← MonObj.comp_one (P x)]
    apply Over.OverMorphism.ext
    refine Eq.trans ?_ h
    show (x.left ≫ ((Over.pullback f).map a).left) ≫ pullback.fst G.hom f = _
    rw [Category.assoc, Category.assoc]
    exact congrArg _ (pullback.lift_fst _ _ _)
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg (fun q => q.left) e
  · exact (Over.w _).trans (Over.w _).symm
end GlobalTheory.EigenGerm
