-- Prove2me | solution 1 for GlobalTheory.SectionUnif.ne_zero_and_psiCmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:49:09.755632+00:00
-- url     : https://prove2.me/submissions/b061a05f-0ccb-4e4d-b36c-12477e1dbc9b

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegDataPsiOfSectionNonzeroFibres
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibrewiseNonzeroSectionProdAndBaseChange
import Definitions.hex_a1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfMemAdjoinInv
import Definitions.hex_24.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationCompleteDVR
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraMore
import Definitions.hex_59.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianGenericFibrePolarizationIso
import Theorems.hex_67.hex_1d.Thm_GlobalTheory_SectionUnif_exists_term_ne_zero
import Theorems.hex_35.hex_fb.Thm_GlobalTheory_SectionUnif_exists_point_of_cmp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_36.hex_c0.Thm_GlobalTheory_ExpCmp_expT_cmp
import Theorems.hex_37.hex_4d.Thm_GlobalTheory_PsiRing_exists_generic_map
import Theorems.hex_b5.hex_90.Thm_GlobalTheory_PsiRing_ne_zero_of_secCmp
import Theorems.hex_4d.hex_b4.Thm_GlobalTheory_T_forall_term_ne_zero_of_psiRelation
import Theorems.hex_dc.hex_bf.Thm_GlobalTheory_T_rigidification_comparison_uniformisation
import Theorems.hex_39.hex_e4.Thm_P2M_GlobalTheory_T_psiCmp_of_secCmp__eef776e36cde
import Theorems.hex_88.hex_31.Thm_P2M_GlobalTheory_T_psiRel_of_expT__de1ddc198711


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.LN GlobalTheory.PsiRing
noncomputable section
open GlobalTheory GlobalTheory.SectionUnif
namespace GlobalTheory.SectionUnif
theorem _root_.solution (h₁ : Laws) (h₂ : Laws2) {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V]
    [IsLocalRing V] {I : Ideal R} (hV : CDvr V) {φ : R →+* V} (hφ : Function.Injective φ) {D : DegPre R}
    {D' : DegData V (IsLocalRing.maximalIdeal V)} {A : PolAV (Sp (FractionRing R))} {A' : PolAV (Sp (FractionRing V))}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {G' : Over (Spec (CommRingCat.of V))} [GrpObj G']
    [IsCommMonObj G'] {U : PreU I D A G} {U' : PreU (IsLocalRing.maximalIdeal V) D'.toPre A' G'}
    {U₀ : Unif (IsLocalRing.maximalIdeal V) D' A' G'} {F : G'.left ⟶ G.left} (C : Cmp φ U U' F)
    (hU : Under U' U₀.toUnifPre) (σ : U.SecGT (𝟙_ _) 1) (f : ∀ α, SecBT D (𝟙_ _) 1 α) (hf : U.ExpT (𝟙_ _) 1 σ f)
    (y : (𝟙_ _ ⊗ G).left) (hy : y ∈ nonzeroLocus σ) :
    (∀ α, ∃ j, (f α).f j ≠ 0) ∧ ∀ psi h, PsiRel (withPsi D psi h) (𝟙_ _) f →
      RigCmp φ (withPsi D psi h) D'.toPre C.β C.v ∧ ∃ gam : (TK V).left ⟶ (TK R).left, gam ≫ jK R = jK V ≫ spMap φ ∧
        PsiCmp (withPsi D psi h) D'.toPre C.β C.v C.xe gam := by
  have := hV.1
  have hV' : AdmBase V (IsLocalRing.maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hV.2.1⟩
  have hm : IsLocalRing.maximalIdeal V ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal V).ne_top
  obtain ⟨σ', f', hf', hσσ, hff⟩ := ExpCmp.expT_cmp R V I _ φ C.map_le D D'.toPre A A' G G' U U' F C 1 σ f hf
  have hcmp : SecCmp D D'.toPre C.β C.v C.xe f f' := hff
  have hrel' := GlobalTheory.T.psiRel_of_expT' h₁ h₂ V _ hV' D' A' G' U' U₀ hU σ' f' hf'
  obtain ⟨y', hy'⟩ := exists_point_of_cmp hφ C 1 σ σ' hσσ y hy
  have hne' : ∀ α, ∃ j, (f' α).f j ≠ 0 := GlobalTheory.T.forall_term_ne_zero_of_psiRelation V D'.toPre f' hrel'
    (exists_term_ne_zero (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge U' 1 σ' f' hf' y' hy')
  refine ⟨ne_zero_of_secCmp C.pbB.1.w hcmp hne', fun psi h hrel => ?_⟩
  have hrig : RigCmp φ (withPsi D psi h) D'.toPre C.β C.v :=
    GlobalTheory.T.rigidification_comparison_uniformisation R V I _ φ hm C.map_le D D'.toPre A G A' G' U U' F C
  obtain ⟨gam, hgam⟩ := exists_generic_map hφ
  exact ⟨hrig, gam, hgam, GlobalTheory.T.psiCmp_of_secCmp' R V φ (withPsi D psi h) D'.toPre C.β C.v C.xe C.pbB C.v_gen C.c_pr hrig f f' hcmp
    hrel hrel' (hne' 0) gam hgam⟩
end GlobalTheory.SectionUnif
