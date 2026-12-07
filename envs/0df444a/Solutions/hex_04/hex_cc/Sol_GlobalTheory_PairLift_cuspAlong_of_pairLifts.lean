-- Prove2me | solution 1 for GlobalTheory.PairLift.cuspAlong_of_pairLifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:12:33.687479+00:00
-- url     : https://prove2.me/submissions/767097b2-9d15-4908-8c05-73338ac18bf0

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockInUnitarySStatement
import Definitions.hex_5d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembersStatement
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_16.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelConjugateTransferStatement
import Definitions.hex_76.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartanStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacterStatement
import Definitions.hex_d2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNegatedSpaceDiscreteSeriesModelTransportStatement
import Definitions.hex_b7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjWeilDatumExchangedPairStatement
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijectionStatement
import Definitions.hex_c7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwineStatement
import Definitions.hex_3c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOnFockStatement
import Definitions.hex_99.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOfVanishOnFockStatement
import Definitions.hex_0e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftsCuspidalOfLowerTowerLiftsVanishStatement
import Definitions.hex_a2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairThetaLiftFactorsThroughIntertwinerStatement
import Definitions.hex_c7.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsAddBlockArrowStatement
import Definitions.hex_79.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrowStatement
import Definitions.hex_d9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrowsStatement
import Definitions.hex_61.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrowsStatement
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_PairLift_rulePar_of_pairPar
import Theorems.hex_b6.hex_e3.Thm_GlobalTheory_PairLift_ModelTr_refl
import Theorems.hex_d2.hex_04.Thm_GlobalTheory_PairLift_exists_conj_neg
import Theorems.hex_ac.hex_1c.Thm_GlobalTheory_PairLift_lifts_toSource
import Theorems.hex_b4.hex_ac.Thm_GlobalTheory_PairLift_lifts_toTarget
import Theorems.hex_55.hex_b3.Thm_GlobalTheory_PairLift_hasInfExp_att
import Theorems.hex_d6.hex_ad.Thm_GlobalTheory_PairLift_haar_of_is
import Theorems.hex_2e.hex_31.Thm_GlobalTheory_PairLift_par_vert
import Theorems.hex_1d.hex_b3.Thm_GlobalTheory_PairLift_par_Xp
import Theorems.hex_77.hex_e4.Thm_GlobalTheory_PairLift_haar_vert
import Theorems.hex_ca.hex_24.Thm_GlobalTheory_PairLift_haar_Xp
import Theorems.hex_6e.hex_b3.Thm_GlobalTheory_PairLift_exp_eta
import Theorems.hex_a9.hex_6d.Thm_GlobalTheory_PairLift_exp_mu
import Theorems.hex_77.hex_ac.Thm_GlobalTheory_PairLift_exp_chi
import Theorems.hex_ee.hex_77.Thm_GlobalTheory_PairLift_isIntwF_of_isItW
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_f2.hex_bd.Thm_GlobalTheory_Adopt_realThetaIntertwiner_adjoint_isRealThetaIntertwiner
import Theorems.hex_db.hex_df.Thm_GlobalTheory_FiltrationEquivalenceRelation_KSt_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_ae.hex_5b.Thm_GlobalTheory_T_contragredientThetaParams_addBlockArrow
import Theorems.hex_68.hex_61.Thm_GlobalTheory_T_contragredientThetaParams_columnArrows
import Theorems.hex_14.hex_84.Thm_GlobalTheory_T_contragredientThetaParams_lastRowArrows
import Theorems.hex_6b.hex_9e.Thm_GlobalTheory_T_contragredientThetaParams_removeBlockArrow
import Theorems.hex_e9.hex_46.Thm_GlobalTheory_T_discrete_series_model_conjugate_transfer
import Theorems.hex_9f.hex_fb.Thm_GlobalTheory_T_exists_negatedSpace_discreteSeriesModelTransport
import Theorems.hex_d9.hex_cf.Thm_GlobalTheory_T_realThetaIntertwiner_adjoint_isRealThetaIntertwiner
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PairLift
variable {D : D7} {θ : InfFam D}
variable {ψ : AddChar (AF D.host.F) ℂ} {ε : Bool} {S T : Node D}
open GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts Formalism.L2.DIV Formalism.L2.Indef
variable {G₀ : Type} [Group G₀] [Fintype G₀] {Pl0 T : Type} {A : FamIn D.what₂.LL G₀ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {G : GridPre R}
namespace GlobalTheory.PairLift
theorem _root_.solution {X : ProvA} (h3 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisUpDownLine X) (h4 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFourth X)
    (h5 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFifth X) (hP : PairLifts D X) (hS : Sizes D) (hR : RowBase R) (hG : G.Is) : CuspAlong G := by
  have hθ := hR.inf
  have rp := fun {S S' aS aT} => rulePar_of_pairPar (S := S) (S' := S') (aS := aS) (aT := aT) h3 h4 h5
  refine ⟨fun t i j hi hj f hf => ?_, fun t i j hi hj f hf => ?_, fun i hi f hf => ?_, fun i hi f hf => ?_,
    fun t j hj f hf => ?_⟩
  · obtain ⟨M₁, κ, h⟩ := GlobalTheory.T.exists_negatedSpace_discreteSeriesModelTransport D _ hθ _ _ (G.V (i + 1) j).M
    have a := hG.arrows.X i j hi hj
    exact lifts_toSource hP hθ (Or.inl rfl) h (ModelTr.refl _)
      (fun τ => rp (by rw [par_vert hG hi hj, par_vert hG hi.le hj]; exact GlobalTheory.T.contragredientThetaParams_addBlockArrow D hS i j τ hi hj)) a.weil
      (fun τ => ⟨hasInfExp_att (exp_chi hG hi τ) (exp_eta hR τ) _, hasInfExp_att (exp_chi hG hi τ) (exp_eta hR τ) _⟩)
      a.vac (isIntwF_of_isItW a.intw) (map_add _) (map_smul _) hf (haar_vert hR hG t hi.le hj)
  · have a := hG.arrows.th t i j hi hj
    exact lifts_toSource hP hθ (Or.inl rfl) (ModelTr.refl _) (ModelTr.refl _)
      (fun τ => rp (by rw [par_vert hG hi hj.le, par_vert hG hi hj]; exact GlobalTheory.T.contragredientThetaParams_removeBlockArrow D hS i j τ hi hj)) a.weil
      (fun τ => ⟨hasInfExp_att (exp_mu hR t hj τ) (exp_eta hR τ) _, hasInfExp_att (exp_mu hR t hj τ) (exp_eta hR τ) _⟩)
      a.vac (isIntwF_of_isItW a.intw) (map_add _) (map_smul _) hf (haar_vert hR hG t hi hj)
  · obtain ⟨M₁, κ, h⟩ := exists_conj_neg hθ (G.P (i + 1)).M
    obtain ⟨M₂, κ', h'⟩ := GlobalTheory.T.discrete_series_model_conjugate_transfer D _ hθ _ _ (G.P i).M
    have a := hG.arrows.dn i hi
    exact lifts_toSource hP hθ (Or.inr rfl) h h'
      (fun τ => rp (by rw [(hG.spaces.P _ hi).par, (hG.spaces.P _ hi.le).par]; exact (GlobalTheory.T.contragredientThetaParams_columnArrows D hS i τ hi).1)) a.weil
      (fun τ => ⟨exp_chi hG hi τ, exp_chi hG hi τ⟩) a.vac
      (GlobalTheory.T.realThetaIntertwiner_adjoint_isRealThetaIntertwiner D _ _ _ _ _ _ _ _ _ _ _ _ _ (fun p => G.ItU i p) (fun _ _ => rfl) a.intw (hG.arrows.up i hi))
      (map_add _) (map_smulₛₗ _) hf (haar_of_is (hG.meas.P i hi.le))
  · obtain ⟨M₁, κ, h⟩ := exists_conj_neg hθ (G.P (i + 1)).M
    obtain ⟨M₂, κ', h'⟩ := GlobalTheory.T.discrete_series_model_conjugate_transfer D _ hθ _ _ (G.P i).M
    exact lifts_toTarget hP hθ h h'
      (fun τ => rp (by rw [(hG.spaces.P _ hi).par, (hG.spaces.P _ hi.le).par]; exact (GlobalTheory.T.contragredientThetaParams_columnArrows D hS i τ hi).2))
      (hG.arrows.dn i hi) (fun τ => ⟨exp_chi hG hi τ, exp_chi hG hi τ⟩) hf (haar_of_is (hG.meas.P _ hi))
  · obtain ⟨M₁, κ, h⟩ := GlobalTheory.T.discrete_series_model_conjugate_transfer D _ hθ _ _ (G.Xp j).M
    obtain ⟨M₂, κ', h'⟩ := GlobalTheory.T.discrete_series_model_conjugate_transfer D _ hθ _ _ (G.Xp (j + 1)).M
    exact lifts_toTarget hP hθ h h'
      (fun τ => rp (by rw [par_Xp hG hj, par_Xp hG hj.le]; exact GlobalTheory.T.contragredientThetaParams_lastRowArrows D hS j τ hj))
      (hG.arrows.col t j hj) (fun τ => ⟨exp_mu hR t hj τ, exp_mu hR t hj τ⟩) hf (haar_Xp hG hj.le)
end GlobalTheory.PairLift
