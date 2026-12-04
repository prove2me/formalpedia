-- Prove2me | solution 1 for GlobalTheory.Models.EllipticModel.not_isIso_tensorTriple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:09.020507+00:00
-- url     : https://prove2.me/submissions/18b27e1a-a13e-4f32-923b-3e5fbb918cdc

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsRetractTensorTriple
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_8f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCommGrpObjWeierstrassScheme
import Definitions.hex_f0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PtHomEqPtHomIffProportional
import Definitions.hex_55.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsUnimodularSolTwoTorsion
import Theorems.hex_c1.hex_bb.Thm_GlobalTheory_Models_exists_retract_tensorTriple
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.EllipticModel
open GlobalTheory.WeierstrassCurve
namespace GlobalTheory.Models.EllipticModel
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) {X : Scheme.{0}}
    (A : Over X) [GrpObj A] [IsCommMonObj A] (hA : IsAbelianScheme A) (h : ¬ Mono A.hom) :
    ¬ IsIso (tensorTriple H A hA).G.hom := by
  intro hi
  obtain ⟨i, r, hir⟩ := exists_retract_tensorTriple (H := H) A hA
  have e : i.left ≫ r.left = 𝟙 A.left := by rw [← Over.comp_left, hir, Over.id_left]
  have : Mono i.left := mono_of_mono_fac e
  exact h (Over.w i ▸ inferInstance)
end GlobalTheory.Models.EllipticModel
