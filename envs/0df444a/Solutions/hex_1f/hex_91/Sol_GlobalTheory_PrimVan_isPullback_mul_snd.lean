-- Prove2me | solution 1 for GlobalTheory.PrimVan.isPullback_mul_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:27:56.993316+00:00
-- url     : https://prove2.me/submissions/f6c362f8-fa81-44b4-a6f8-e4aac35c480a

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.Descent.freeIso_hom



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw GlobalTheory.PrimNorm
noncomputable section
open GlobalTheory GlobalTheory.PrimVan
variable {X Y Y' : Scheme.{0}}
variable {K : Type} [Field K] {B : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
  {M : LB B.left}
omit [IsCommMonObj B]
namespace GlobalTheory.PrimVan
theorem _root_.solution : IsPullback μ[B].left (snd B B).left B.hom B.hom := by
  have e : fst B B * snd B B = μ[B] := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  let α : B ⊗ B ≅ B ⊗ B :=
    { hom := lift (fst B B * snd B B) (snd B B)
      inv := lift (fst B B * (snd B B)⁻¹) (snd B B)
      hom_inv_id := by
        ext1
        · simp [MonObj.comp_mul, GrpObj.comp_inv]
        · simp
      inv_hom_id := by
        ext1
        · simp [MonObj.comp_mul]
        · simp }
  refine (IsPullback.of_hasPullback B.hom B.hom).of_iso ((Over.forget _).mapIso α).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [← e]
    exact congrArg (·.left) (show fst B B ≫ 𝟙 B = α.inv ≫ (fst B B * snd B B) by
      simp [α, MonObj.comp_mul])
  · exact congrArg (·.left) (show snd B B ≫ 𝟙 B = α.inv ≫ snd B B by simp [α])
end GlobalTheory.PrimVan
