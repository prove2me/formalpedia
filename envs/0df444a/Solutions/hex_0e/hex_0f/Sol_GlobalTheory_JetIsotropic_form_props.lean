-- Prove2me | solution 1 for GlobalTheory.JetIsotropic.form_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:40:20.623805+00:00
-- url     : https://prove2.me/submissions/064e4116-e890-48f6-893e-2e34c5acb5ac

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChange
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_99.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingMorphismUniqueness
import Theorems.hex_67.hex_9d.Thm_GlobalTheory_JetIsotropic_corrForm_antisymm
import Theorems.hex_8d.hex_95.Thm_GlobalTheory_JetIsotropic_polForm_diag
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_88.hex_0f.Thm_GlobalTheory_AbDual_cupSquare_of_free
import Theorems.hex_45.hex_a7.Thm_GlobalTheory_AbDual_exists_isCorrForm
import Theorems.hex_4a.hex_78.Thm_GlobalTheory_AbDual_smooth_prod
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_HermFrame_IsHermFrame_two
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_83.hex_8f.Thm_GlobalTheory_ThetaCompare_Reg_two
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.AbDual GlobalTheory.CechPic GlobalTheory.AbLaw GlobalTheory.Published GlobalTheory.CatCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JetIsotropic
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R : Type} [CommRing R] [IsDomain R] [CharZero R]
  {I : Type} [Fintype I]
namespace GlobalTheory.JetIsotropic
theorem _root_.solution (HR : AbelianDeRham) (X : Obj F 𝔠 (Sp R)) (N : I → Module.End R (HdR X.A)) (hN : admitted X N)
    (c : 𝔠.elt) :
    ∃ φ₀ : HdR X.A →ₗ[R] HdR X.A →ₗ[R] R, IsCorrForm (dp0 R) (𝟙 _) X.A X.A (X.P c) φ₀ ∧
      (∀ x ∈ Fil X.A, ∀ y ∈ Fil X.A, φ₀ x y = 0) ∧ (∀ i x y, φ₀ (N i x) y + φ₀ x (N i y) = 0) ∧
      ∀ i j x y, φ₀ (N i x) (N j y) = 0 := by
  have C := cupSquare_of_free HR.1 (AbelianSchemeGerms.isAbelianScheme_tensor X.A X.A X.ab X.ab) (smooth_prod X.dim X.dim)
  obtain ⟨φ₀, hφ₀⟩ := exists_isCorrForm C (X.isLB c) (X.rig₁ c) (X.rig₂ c)
  have anti := corrForm_antisymm C (X.isLB c) (X.symm c) hφ₀
  obtain ⟨ψ, hψ, eψ⟩ := polForm_diag hφ₀
  have two : ∀ x y, ψ x y = 2 * φ₀ x y := fun x y ↦ by rw [eψ, anti y x]; ring
  have canc : ∀ r : R, 2 * r = 0 → r = 0 := fun r h ↦ (mul_eq_zero.1 h).resolve_left two_ne_zero
  obtain ⟨s1, s2⟩ := hN.2.2 c ψ hψ
  have iso := (HR.2.2.2.2 R X.A _ X.ab X.dim (X.diag c) (pull_isLB (X.isLB c) _) ψ hψ).1
  refine ⟨φ₀, hφ₀, fun x hx y hy ↦ canc _ (by rw [← two]; exact iso x hx y hy), fun i x y ↦ canc _ ?_,
    fun i j x y ↦ canc _ ?_⟩
  · rw [mul_add, ← two, ← two]; exact s1 i x y
  · rw [← two]; exact s2 i j x y
end GlobalTheory.JetIsotropic
