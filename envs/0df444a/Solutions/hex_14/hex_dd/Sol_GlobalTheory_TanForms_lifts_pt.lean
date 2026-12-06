-- Prove2me | solution 1 for GlobalTheory.TanForms.lifts_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:03:44.299823+00:00
-- url     : https://prove2.me/submissions/d8680db2-f6ef-4d56-9b3a-8a00dbd436a0

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_f9.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueRingHomOfSqZeroExtPointAffineStatement
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationSqZeroPointsUnitToPointStatement
import Definitions.hex_0e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOneFormsIsBaseChangeTangentRep
import Theorems.hex_75.hex_1f.Thm_GlobalTheory_TanForms_sp_comp
import Theorems.hex_81.hex_ad.Thm_GlobalTheory_TanForms_sp_id
import Theorems.hex_a9.hex_05.Thm_GlobalTheory_TanForms_sp_inj
import Theorems.hex_7a.hex_6d.Thm_GlobalTheory_TanForms_derHom_derOf
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_3d.hex_41.Thm_GlobalTheory_T_existsUnique_ringHom_of_sqZeroExt_point_affine
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TanForms
variable {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A]
variable (U : A.left.affineOpens) {M : Type} [AddCommGroup M] [Module (Sec A.hom U.1) M]
  [Module (Sec A.hom U.1)ᵐᵒᵖ M] [IsCentralScalar (Sec A.hom U.1) M] [Module R M] [IsScalarTower R (Sec A.hom U.1) M]
namespace GlobalTheory.TanForms
theorem _root_.solution (z : Sp (TrivSqZeroExt (Sec A.hom U.1) M) ⟶ A.left) (hz : Lifts A.hom (affPt A.hom U) z) :
    ∃ d : Derivation R (Sec A.hom U.1) M, pt A U d = z := by
  obtain ⟨c, ⟨hc1, hc2⟩, -⟩ := GlobalTheory.T.existsUnique_ringHom_of_sqZeroExt_point_affine R A.left A.hom U (Sec A.hom U.1) M (RingHom.id _) z
    (by rw [sp_id, Category.id_comp]; exact hz.2)
  have h2 : c.comp (algebraMap R (Sec A.hom U.1)) =
      (TrivSqZeroExt.inlHom (Sec A.hom U.1) M).comp (algebraMap R (Sec A.hom U.1)) := by
    apply sp_inj
    rw [← sp_comp, ← affPt_w, ← Category.assoc, hc1]
    exact hz.1
  have hc2' : ∀ b, (c b).fst = b := hc2
  have h2' : ∀ r, c (algebraMap R (Sec A.hom U.1) r) = TrivSqZeroExt.inl (algebraMap R (Sec A.hom U.1) r) :=
    fun r ↦ RingHom.congr_fun h2 r
  refine ⟨derOf c hc2' h2', ?_⟩
  rw [pt, derHom_derOf, hc1]
end GlobalTheory.TanForms
