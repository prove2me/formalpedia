-- Prove2me | solution 1 for GlobalTheory.UnifDescent.exists_expandsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:53:49.653177+00:00
-- url     : https://prove2.me/submissions/9fb5b78e-8acb-4111-b895-42d16c0bff6e

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEqIffExpansionEq
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_42.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijOfOnto
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfExpBij
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfLaws
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_30.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationChartValueFormsCorrespondStatement
import Definitions.hex_70.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBaseStatement
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnifOfCmp
import Theorems.hex_78.hex_2e.Thm_GlobalTheory_UnifDescent_exists_restrict
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_ExpInt_secScal_sval
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_3a.hex_c7.Thm_GlobalTheory_T_existsUnique_expansion_section_admissible_base
import Theorems.hex_dc.hex_20.Thm_GlobalTheory_T_uniformisation_chart_value_forms_correspond
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_e5.hex_da.Thm_P2M_GlobalTheory_FamPull_comp_fam_B_04005a41a3d0
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifDescent
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
namespace GlobalTheory.UnifDescent
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) (hE : Ega) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    {I : Ideal R} (hR : AdmBase R I) (hI : I ≠ ⊤) {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] (U : PreU I D.toPre A G) (U₀ : UnifPre I D A G) (hU : Under U U₀) (k : ℕ) (σ₀ : H0 U₀.LG.L k) :
    ∃ f₀, ∀ e, U₀.ExpandsAt e k σ₀ f₀ := by
  obtain ⟨σ₁, h₁⟩ : ∃ σ₁ : H0 U.P.L.L k, HEq σ₁ σ₀ :=
    (by rintro _ _ rfl σ; exact ⟨σ, HEq.rfl⟩ :
      ∀ L L' : RigLB G, L = L' → ∀ σ : H0 L'.L k, ∃ σ₁ : H0 L.L k, HEq σ₁ σ) _ _ hU.2.1 σ₀
  obtain ⟨σ, hσ⟩ := exists_restrict U.P.L.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => (k : ℤ)) (snd (𝟙_ _) G).left
    (fun _ => (snd (𝟙_ _) G).left) (fun _ => (Category.comp_id _).symm) σ₁
  obtain ⟨f, hf, -⟩ := GlobalTheory.T.existsUnique_expansion_section_admissible_base hL hL₂ hE R I hR hI D.toPre A G U k σ
  let n : D.toPre.P.A ⟶ 𝟙_ _ ⊗ D.toPre.P.A := lift (toUnit _) (𝟙 _)
  have n₁ : n.left ≫ (snd (𝟙_ _) D.toPre.P.A).left = 𝟙 _ :=
    congrArg (fun q => q.left) (lift_snd _ _ : n ≫ snd _ _ = 𝟙 _)
  have n₂ : (snd (𝟙_ _) D.toPre.P.A).left ≫ n.left = 𝟙 _ :=
    congrArg (fun q => q.left) (show snd _ _ ≫ n = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (by simp [n]))
  have hφ : ∀ α κ, famφT D.toPre (𝟙_ _) α κ = (snd (𝟙_ _) D.toPre.P.A).left ≫ D.toPre.famφB α κ := fun α κ => by
    rw [FamPull.comp_famφB]
    fin_cases κ
    exacts [rfl, congrArg (fun q : 𝟙_ _ ⊗ D.toPre.P.A ⟶ D.toPre.P.A => q.left)
      (mul_comm (snd (𝟙_ _) D.toPre.P.A) (cP D.toPre _ α)), rfl, rfl]
  choose f₀ hf₀ using fun α => exists_restrict D.toPre.P.L _ _ n.left (D.toPre.famφB α)
    (fun κ => by rw [hφ, ← Category.assoc, n₁, Category.id_comp]) (f α)
  refine ⟨f₀, ((GlobalTheory.T.uniformisation_chart_value_forms_correspond hL hL₂ R I D A G U.semi).2.2 U U₀ hU k σ f σ₀ f₀ (fun σ₂ h₂ z J hJ => ?_)
    (fun α z J hJ => ?_)).1 hf⟩
  · obtain rfl : σ₂ = σ₁ := eq_of_heq (h₂.trans h₁.symm)
    rw [← SectionScalarValuation.secScal_sval hσ _ z hJ, Category.id_comp]
  · rw [← SectionScalarValuation.secScal_sval (hf₀ α) _ z hJ, n₂]
end GlobalTheory.UnifDescent
