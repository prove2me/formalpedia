-- Prove2me | solution 1 for UpperTheory.rosati_polarised_descends_finite_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:55:14.022343+00:00
-- url     : https://prove2.me/submissions/b7fab3a3-2a1b-4bb1-9e5b-41750b1737c9

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeDescentSmoothDimension
import Definitions.hex_92.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfFieldExtensionBaseChange
import Definitions.hex_33.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RigidifiedSymmetricKernelTrivialDescendFieldExt
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedRingActionDescendOfGenerators
import Definitions.hex_25.hex_82.Def_Development_AutomorphicArithmetic_DivisorFrames_RosatiPolarisedDescendsFiniteField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_9b.hex_04.Thm_GlobalTheory_AmpleDescent_relAmple_of_fieldExtension
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_61.hex_c0.Thm_GlobalTheory_FieldDescentAb_isAbelianScheme_and_relDim_descend
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_ea.hex_de.Thm_GlobalTheory_LBLimit_exists_lb_of_isLimit
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_05.hex_4e.Thm_GlobalTheory_PolDescent_rigidified_sym_kTriv_descend
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_e0.hex_fc.Thm_GlobalTheory_RosatiDescent_rosatiAdj_descend
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_bc.hex_f4.Thm_GlobalTheory_TorusPart_exists_isActPull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
private theorem lb_descends (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (X X₀ : Scheme.{0}) (f : X ⟶ Sp Ω)
    (f₀ : X₀ ⟶ Sp K) (π : X ⟶ X₀) [QuasiCompact f₀] [QuasiSeparated f₀] (L : LB X)
    (H : IsPullback π f f₀ (spMap (algebraMap K Ω))) (hL : L.IsLB) :
    ∃ S : Finset Ω, ∀ (F : IntermediateField K Ω), (S : Set Ω) ⊆ F → ∀ (X₁ : Scheme.{0}) (f₁ : X₁ ⟶ Sp F)
      (π₁ : X₁ ⟶ X₀) (j : X ⟶ X₁), IsPullback π₁ f₁ f₀ (spMap (algebraMap K F)) → j ≫ π₁ = π →
      j ≫ f₁ = f ≫ spMap (algebraMap F Ω) → ∃ L₁ : LB X₁, L₁.IsLB ∧ LBIso L (L₁.pull j) := by
  classical
  let ρ : ∀ s : (Finset Ω)ᵒᵖ, X ⟶ (Spread.bcDiagram f₀ Ω).obj s := fun s =>
    H.isoPullback.hom ≫ (Spread.bcCone f₀ Ω).π.app s
  have w : ∀ {s t} (g : s ⟶ t), ρ s ≫ (Spread.bcDiagram f₀ Ω).map g = ρ t := fun g =>
    (Category.assoc _ _ _).trans (congrArg _ ((Spread.bcCone f₀ Ω).w g))
  have hc : IsLimit (schemeConeOfFamily _ ρ w) :=
    (Spread.isLimitBcCone f₀ Ω).ofIsoLimit (Cone.ext H.isoPullback fun _ => rfl).symm
  obtain ⟨s, M, hM, -, h⟩ := LBLimit.exists_lb_of_isLimit _ ρ w hc L hL
  refine ⟨s.unop, fun F hS X₁ f₁ π₁ j H₁ hj₁ hj₂ => ?_⟩
  have hsub : Algebra.adjoin K (s.unop : Set Ω) ≤ F.toSubalgebra := Algebra.adjoin_le hS
  let φ : Algebra.adjoin K (s.unop : Set Ω) →+* F :=
    (Algebra.adjoin K (s.unop : Set Ω)).val.toRingHom.codRestrict F (fun x => hsub x.2)
  let q : X₁ ⟶ pullback f₀ (spMap (algebraMap K (Algebra.adjoin K (s.unop : Set Ω)))) :=
    pullback.lift π₁ (f₁ ≫ spMap φ) (by
      rw [H₁.w, Category.assoc, ← spMap_comp]
      rfl)
  refine ⟨M.pull q, pull_isLB hM _, h X₁ j q ?_⟩
  show j ≫ q = H.isoPullback.hom ≫ Spread.bcMap f₀ (Algebra.adjoin K (s.unop : Set Ω)).val
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, hj₁, Category.assoc, Spread.bcMap_fst,
      IsPullback.isoPullback_hom_fst]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hj₂, Category.assoc, ← spMap_comp,
      Category.assoc, Spread.bcMap_snd, IsPullback.isoPullback_hom_snd_assoc]
    rfl
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
namespace UpperTheory
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] [Module.Finite ℤ O] (c : O →+* O) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
        [Algebra.IsAlgebraic K Ω] (B : Over (Sp K)) [GrpObj B], IsAbelianScheme B → ∀ (j₀ : OAct O B) (P : Out.PolAV (Sp Ω))
        (j : OAct O P.A) (ψ : P.A.left ⟶ B.left), IsActPull j j₀ (spMap (algebraMap K Ω)) ψ → IsRosati c P j →
        ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ ∃ (P₁ : Out.PolAV (Sp F)) (j₁ : OAct O P₁.A)
          (ψ₁ : P₁.A.left ⟶ B.left), IsActPull j₁ j₀ (spMap (algebraMap K F)) ψ₁ ∧ IsRosati c P₁ j₁ := by
  intro O _ _ c K Ω _ _ _ _ B _ hB j₀ P j ψ hψ hR
  have := hB.proper
  have := hB.comm
  obtain ⟨S, hS⟩ := lb_descends K Ω P.A.left B.left P.A.hom B.hom ψ P.L hψ.1.1 P.isLB
  let F : IntermediateField K Ω := IntermediateField.adjoin K (S : Set Ω)
  have hF : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨F, hF, ?_⟩
  have e : spMap (algebraMap K Ω) = spMap (algebraMap F Ω) ≫ spMap (algebraMap K F) :=
    spMap_comp (algebraMap K F) (algebraMap F Ω)
  have hp := exists_isActPull (spMap (algebraMap K F)) j₀
  let χ : P.A.left ⟶ ((Over.pullback (spMap (algebraMap K F))).obj B).left :=
    hp.1.1.lift ψ (P.A.hom ≫ spMap (algebraMap F Ω)) (by rw [hψ.1.1.w, e, Category.assoc])
  have h₁ : χ ≫ pullback.fst B.hom (spMap (algebraMap K F)) = ψ := hp.1.1.lift_fst _ _ _
  have h₂ : χ ≫ ((Over.pullback (spMap (algebraMap K F))).obj B).hom = P.A.hom ≫ spMap (algebraMap F Ω) :=
    hp.1.1.lift_snd _ _ _
  have hG : IsGrpPullback P.A ((Over.pullback (spMap (algebraMap K F))).obj B) (spMap (algebraMap F Ω)) χ :=
    IsGrpPullback.cancel hp.1 (hψ.1.congr e h₁.symm) h₂
  obtain ⟨L₁, hL₁, hL⟩ := hS F (IntermediateField.subset_adjoin _ _) _ _ _ χ hp.1.1 h₁ h₂
  obtain ⟨hab, hdim⟩ := FieldDescentAb.isAbelianScheme_and_relDim_descend _ Ω (algebraMap F Ω) _ P.A χ hG P.isAb
  obtain ⟨hr, hs, hk⟩ :=
    PolDescent.rigidified_sym_kTriv_descend _ Ω (algebraMap F Ω) _ P.A χ L₁ P.L hab hG hL₁ P.isLB hL
  have hamp := AmpleDescent.relAmple_of_fieldExtension _ Ω (algebraMap F Ω) _ P.A χ L₁ P.L hab hG hL₁ P.isLB hL P.ample
  have hact : ∀ a, (j.act a).left ≫ χ = χ ≫ ((OAct.pullback (spMap (algebraMap K F)) B j₀).act a).left := fun a => by
    apply hp.1.1.hom_ext
    · rw [Category.assoc, h₁, Category.assoc, hp.2, ← Category.assoc, h₁, hψ.2]
    · rw [Category.assoc, h₂, ← Category.assoc, Over.w, Category.assoc, Over.w, h₂]
  refine ⟨⟨_, hab, P.g, hdim _ P.smoothDim, L₁, hL₁, hr P.rigid, hs P.sym, hamp, hk P.ktriv⟩,
    OAct.pullback (spMap (algebraMap K F)) B j₀, _, hp, fun a => ?_⟩
  have := P.isAb.comm
  exact RosatiDescent.rosatiAdj_descend (algebraMap F Ω) hab hG hL₁ P.isLB hL (hact a) (hact (c a)) (hR a)
end UpperTheory
