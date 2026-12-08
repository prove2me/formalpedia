-- Prove2me | solution 1 for P2M_GlobalTheory_ThetaTransform_exists_transport__28bbe1febf36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:42:15.986717+00:00
-- url     : https://prove2.me/submissions/99f0ea37-d7e0-4df2-a157-c63f6b6b576a

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_0e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CtxExists
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_8f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RapidDecayAdelicIntegrablePeriodisationContinuou
import Definitions.hex_42.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfThetaHeisenbergTranslates
import Definitions.hex_6d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContDiffOfHeisenbergDerivativeClosedClassStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpaceStatement
import Definitions.hex_e0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySchroedingerOpenFiniteSubgrStatement
import Definitions.hex_8e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAdelicThetaTransformSymplecticOfDecayStatement
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtHeisenbergOperatorThetaTransformRealLiStatement
import Definitions.hex_0b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtInverseThetaTransformHeisenbergOneParaStatement
import Definitions.hex_80.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartzStatement
import Definitions.hex_fb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousKeepPartsStatement
import Definitions.hex_4d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCoordinatesRationalMatricesOntoRationalStatement
import Definitions.hex_75.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformInverseTransformEqQuasiPeriodicStatement
import Definitions.hex_cc.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseThetaTransformHasLevelCompactFiniteSupporStatement
import Definitions.hex_06.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecayStatement
import Definitions.hex_87.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInverseThetaTransformOnRealTranslatesStatement
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTrans
import Theorems.hex_7f.hex_ce.Thm_GlobalTheory_ThetaTransform_exists_transport
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f7.hex_ea.Thm_GlobalTheory_HeckeConj_exists_transport
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (incM)
open GlobalTheory.ThetaTransform GlobalTheory.SWQ Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransform
namespace GlobalTheory.ThetaTransform
theorem _root_.solution {V W G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Monoid G]
    (p : Submodule ℂ V) (Θ : V → W) (P : W → Prop) (hadd : ∀ x ∈ p, ∀ y ∈ p, Θ (x + y) = Θ x + Θ y)
    (hsm : ∀ (c : ℂ) x, Θ (c • x) = c • Θ x) (hinj : ∀ x ∈ p, ∀ y ∈ p, Θ x = Θ y → x = y)
    (hon : ∀ f, P f ↔ ∃ x ∈ p, Θ x = f) (ω : G →* Module.End ℂ W) (hω : ∀ g f, P f → P (ω g f)) :
    ∃ om : G →* Module.End ℂ V, ∀ g, ∀ x ∈ p, om g x ∈ p ∧ Θ (om g x) = ω g (Θ x) := by
  let L : p →ₗ[ℂ] W :=
    { toFun := fun x => Θ x.1
      map_add' := fun x y => hadd _ x.2 _ y.2
      map_smul' := fun c x => hsm c x.1 }
  have hmem : ∀ f, f ∈ LinearMap.range L ↔ P f := fun f =>
    ⟨fun ⟨x, h⟩ => (hon f).2 ⟨x.1, x.2, h⟩, fun hf => let ⟨x, hx, h⟩ := (hon f).1 hf; ⟨⟨x, hx⟩, h⟩⟩
  obtain ⟨om, hom⟩ := exists_transport p L (fun x y h => Subtype.ext (hinj _ x.2 _ y.2 h)) ω
    fun g f hf => (hmem _).2 (hω g f ((hmem f).1 hf))
  exact ⟨om, fun g x hx => let ⟨h1, h2⟩ := hom g ⟨x, hx⟩; ⟨h1, h2⟩⟩
end GlobalTheory.ThetaTransform
