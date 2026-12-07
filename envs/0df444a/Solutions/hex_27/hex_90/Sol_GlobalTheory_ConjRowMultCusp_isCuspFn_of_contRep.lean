-- Prove2me | solution 1 for GlobalTheory.ConjRowMultCusp.isCuspFn_of_contRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:21:11.772924+00:00
-- url     : https://prove2.me/submissions/eb861d46-6893-4300-b56e-2debd2d039bb

import Mathlib
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ThetaIdentityOfMapsAll
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_KerJoinS
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_11.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOnto
import Definitions.hex_8d.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoRep
import Definitions.hex_3d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiCongrLeftUpdate
import Definitions.hex_51.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiscreteSeriesTestDataOfNoncompactGaps
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Definitions.hex_91.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneMemKg
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConsequencesOfDsClass
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScaleNormalisedLocalReading
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalSubspaceClosedRightTranslationStable
import Definitions.hex_7b.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTIota
import Definitions.hex_db.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralTranslateOfSets
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateIntertwinerValuesIsCuspFun
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_25.hex_ea.Thm_GlobalTheory_CuspSubspace_constTerm_congr
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_5f.hex_26.Thm_GlobalTheory_RightRegFund_ae_rep
import Theorems.hex_29.hex_48.Thm_GlobalTheory_T_adelicUnitaryHaar_bi_invariant
import Theorems.hex_17.hex_7a.Thm_GlobalTheory_T_rationalUnitaryPoints_discrete_fundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjRowMultCusp
namespace GlobalTheory.ConjRowMultCusp
theorem _root_.solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) {F : L2X X} {ψ : X.B.I.GA → ℂ}
    (hψ : Formalism.L2.SG.EvalTOntoRep.IsContRep X F ψ) (hF : X.B.I.IsCuspFn (X.B.I.muA X.B.μf) (X.B.I.ext F)) :
    X.B.I.IsCuspFn (X.B.I.muA X.B.μf) ψ := by
  obtain ⟨hc, hi, he⟩ := hψ
  have hfund := X.B.fund_spec
  obtain ⟨hT, hL, hS, -⟩ := GlobalTheory.CongTop.adelic_topology X.B.I
  obtain ⟨Γ, hΓ, hcΓ, -⟩ := GlobalTheory.T.rationalUnitaryPoints_discrete_fundamentalDomain X.B.I
  obtain ⟨hl, -, -, -, hop⟩ := GlobalTheory.T.adelicUnitaryHaar_bi_invariant X.B.I X.B.μf
  have : BorelSpace X.B.I.GA := inferInstance
  have : (X.B.I.muA X.B.μf).IsMulLeftInvariant := ⟨hl⟩
  have : SFinite (X.B.I.muA X.B.μf) := by unfold Formalism.MainNotions.S.AutInst.muA; infer_instance
  have hr : ∀ y, ∃ γ : Γ, X.B.I.rep X.B.fund y = (γ : X.B.I.GA) * y ∧ X.B.I.rep X.B.fund y ∈ X.B.fund := by
    intro y
    have h := hfund.2.1 y
    have e : X.B.I.rep X.B.fund y = h.choose * y := by
      unfold Formalism.MainNotions.S.AutInst.rep; exact dif_pos h
    have hm : h.choose ∈ (Γ : Set X.B.I.GA) := by
      have k := h.choose_spec.1
      generalize h.choose = z at k ⊢
      rw [hΓ]; exact k
    exact ⟨⟨h.choose, hm⟩, e, e ▸ h.choose_spec.2⟩
  have hext : X.B.I.ext F =ᵐ[X.B.I.muA X.B.μf] ψ := by
    filter_upwards [GlobalTheory.RightRegFund.ae_rep hfund.1 hr he] with y hy
    obtain ⟨γ, h1, -⟩ := hr y
    unfold Formalism.MainNotions.S.AutInst.ext
    rw [hy, h1, hi _ (hΓ ▸ γ.2)]
  intro W hW ν hν
  have := hν.1
  filter_upwards [hF W hW ν hν, GlobalTheory.CuspSubspace.constTerm_congr ν hext] with x a b
  rw [← b, a]
end GlobalTheory.ConjRowMultCusp
