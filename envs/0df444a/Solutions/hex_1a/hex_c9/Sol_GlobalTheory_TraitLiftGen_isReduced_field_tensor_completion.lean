-- Prove2me | solution 1 for GlobalTheory.TraitLiftGen.isReduced_field_tensor_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:32:41.473299+00:00
-- url     : https://prove2.me/submissions/58a3ef86-99f0-4e38-98b7-3ad9463c4e8c

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionUnramifiedNormal
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkCharZeroEssFiniteType
import Definitions.hex_32.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionReducedOfJacobson
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrLiftEtaleStalk
import Theorems.hex_b6.hex_be.Thm_GlobalTheory_TraitLiftGen_isReduced_completion_tensor_finite
import Theorems.hex_eb.hex_8e.Thm_GlobalTheory_TraitLiftGen_isReduced_tensor_of_isIntegralClosure
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_7f.hex_5b.Thm_GlobalTheory_FrameCmp_Ind_of_injective
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.TraitLiftGen
namespace GlobalTheory.TraitLiftGen
theorem _root_.solution (A k : Type) [CommRing A] [IsLocalRing A] [Algebra.EssFiniteType ℤ A]
    [Field k] [Algebra A k] : IsReduced (k ⊗[A] AdicCompletion (maximalIdeal A) A) := by
  haveI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing ℤ A
  haveI : Module.Flat A (AdicCompletion (maximalIdeal A) A) := AdicCompletion.flat_of_isNoetherian _
  have key : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω],
      IsReduced (Ω ⊗[A] AdicCompletion (maximalIdeal A) A) := by
    intro Ω _ _ _
    have h1 : IsReduced (AdicCompletion (maximalIdeal A) A ⊗[A] integralClosure A Ω) := by
      refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
      haveI : Algebra.FiniteType A B := (Subalgebra.fg_iff_finiteType B).mp hB
      haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_injective B.val Subtype.val_injective
      haveI : Module.Finite A B := Algebra.IsIntegral.finite
      exact isReduced_completion_tensor_finite A B
    haveI h2 : IsReduced (integralClosure A Ω ⊗[A] AdicCompletion (maximalIdeal A) A) :=
      isReduced_of_injective _ (Algebra.TensorProduct.comm A _ _).injective
    exact isReduced_tensor_of_isIntegralClosure A _ (integralClosure A Ω) Ω
  haveI := key (AlgebraicClosure k)
  exact isReduced_of_injective (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A k (AlgebraicClosure k))
      (AlgHom.id A (AdicCompletion (maximalIdeal A) A)))
    (Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap k (AlgebraicClosure k)).injective)
end GlobalTheory.TraitLiftGen
