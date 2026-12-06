-- Prove2me | solution 1 for GlobalTheory.PullbackGenericTensor.isField_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:16:36.224625+00:00
-- url     : https://prove2.me/submissions/b7c20a03-6f87-4ddd-83f9-5e7a8f631c48

import Mathlib
import Definitions.hex_10.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPointResidueNonzero
import Definitions.hex_97.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPullbackResidueField
import Theorems.hex_45.hex_95.Thm_GlobalTheory_PullbackGenericTensor_isField_of_surjective
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_FibreFlat_FlatOver_tensor
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_93.hex_57.Thm_GlobalTheory_PullbackFinitePoint_residueDegree_ne_zero_iff_finite
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.PullbackGenericTensor
namespace GlobalTheory.PullbackGenericTensor
theorem _root_.solution :
    (∀ (R : CommRingCat.{0}) (q : Spec R), (∀ q' : Spec R, q' = q) → IsField ((Spec R).presheaf.stalk q) → IsField R) →
    ∀ {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) [IsIntegral (Limits.pullback f g)],
    IsPreimmersion (Scheme.Pullback.Triplet.ofPoint (genericPoint (Limits.pullback f g : Scheme.{0}))).SpecTensorTo →
    g.residueDegree (Limits.pullback.snd f g (genericPoint (Limits.pullback f g : Scheme.{0}))) ≠ 0 →
    IsField (Scheme.Pullback.Triplet.ofPoint (genericPoint (Limits.pullback f g : Scheme.{0}))).tensor := by
  intro H X Y S f g _ hpre hdeg
  set η : ↥(Limits.pullback f g) := genericPoint (Limits.pullback f g : Scheme.{0}) with hη
  set T : Scheme.Pullback.Triplet f g := Scheme.Pullback.Triplet.ofPoint η with hT
  have hg : ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.Finite :=
    ((PullbackFinitePoint.residueDegree_ne_zero_iff_finite g _).1 hdeg).comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (S.residueFieldCongr T.hy).inv).2)
  have hl : T.tensorInl.hom.Finite :=
    RingHom.finite_isStableUnderBaseChange.pushout_inl RingHom.finite_respectsIso _ _ hg
  have hmax : ∀ p : PrimeSpectrum T.tensor, p.asIdeal.IsMaximal := by
    intro p
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' T.tensorInl.hom hl.to_isIntegral p.asIdeal ?_
    have hp : (p.asIdeal.comap T.tensorInl.hom).IsPrime := inferInstance
    rw [Ideal.eq_bot_of_prime (p.asIdeal.comap T.tensorInl.hom)]
    exact Ideal.bot_isMaximal
  let q : Spec T.tensor := Scheme.Pullback.SpecOfPoint η
  have hs : T.SpecTensorTo q = η := Scheme.Pullback.SpecTensorTo_SpecOfPoint η
  have hq : ∀ q' : Spec T.tensor, q' = q := by
    intro q'
    have h1 : T.SpecTensorTo q ⤳ T.SpecTensorTo q' := hs ▸ genericPoint_specializes _
    have h2 : q ⤳ q' := (T.SpecTensorTo.isEmbedding.isInducing.specializes_iff).1 h1
    have h3 : (q : PrimeSpectrum T.tensor).asIdeal ≤ (q' : PrimeSpectrum T.tensor).asIdeal :=
      (PrimeSpectrum.le_iff_specializes (q : PrimeSpectrum T.tensor) q').2 h2
    exact (PrimeSpectrum.ext ((hmax q).eq_of_le (q' : PrimeSpectrum T.tensor).isPrime.ne_top h3)).symm
  have hη' : IsField ((Limits.pullback f g : Scheme.{0}).presheaf.stalk (T.SpecTensorTo q)) := by
    rw [hs]
    exact Field.toIsField (Limits.pullback f g : Scheme.{0}).functionField
  exact H T.tensor q hq (isField_of_surjective _ (T.SpecTensorTo.stalkMap_surjective q) hη')
end GlobalTheory.PullbackGenericTensor
