-- Prove2me | solution 1 for GlobalTheory.LatExchPf.gen_mem_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:35:24.46521+00:00
-- url     : https://prove2.me/submissions/acd72de4-c830-4fe8-9d4b-9da525acb5f0

import Mathlib
import Definitions.hex_1a.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsCoreLat
import Definitions.hex_7c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacter
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_9e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoreChainAdjointLatticeExchange
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_LatExchPf_starLE_pow
import Theorems.hex_f8.hex_c8.Thm_GlobalTheory_LatExchPf_starLE_b
import Theorems.hex_c7.hex_71.Thm_GlobalTheory_LatExchPf_AA_eq
import Theorems.hex_de.hex_d5.Thm_GlobalTheory_LatExchPf_gen_congr
import Theorems.hex_fb.hex_21.Thm_GlobalTheory_LatExchPf_gen_negSp
import Theorems.hex_91.hex_03.Thm_GlobalTheory_LatExchPf_adelicHomHermitianRankOneMap_add_source
import Theorems.hex_62.hex_eb.Thm_GlobalTheory_LatExchPf_adelicHomHermitianRankOneMap_add_target
import Theorems.hex_6f.hex_3a.Thm_GlobalTheory_LatExchPf_adelicHomHermitianRankOneMap_zero_source
import Theorems.hex_4d.hex_97.Thm_GlobalTheory_LatExchPf_adelicHomHermitianRankOneMap_zero_target
import Theorems.hex_1f.hex_0d.Thm_GlobalTheory_LatExchPf_adelicHomHermitianRankOneMap_smul_source
import Theorems.hex_f2.hex_6b.Thm_GlobalTheory_LatExchPf_adelicHomHermitianRankOneMap_smul_target
import Theorems.hex_ac.hex_51.Thm_GlobalTheory_LatExchPf_fi_neg
import Theorems.hex_da.hex_b4.Thm_GlobalTheory_LatExchPf_fi_mul_int
import Theorems.hex_a9.hex_36.Thm_GlobalTheory_LatExchPf_fi_mul_star_int
import Theorems.hex_0c.hex_8a.Thm_GlobalTheory_LatExchPf_smul_int_eq
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows GlobalTheory.CoreOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct nonZeroDivisors ComplexConjugate
open GlobalTheory.PairLift (adjO)
open GlobalTheory GlobalTheory.LatExchPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LatExchPf
theorem _root_.solution {V V' : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    {Λ' : Submodule (𝓞 D.host.E) (Fin V'.rank → D.host.E)} (i : ℕ) (P : HeightOneSpectrum (𝓞 D.host.F) → Prop)
    {α : Af D.host.F} (hα : α ∈ intAf D.host.F) (hαP : ∀ v, ¬ P v → evalV D.host.F v α = 0)
    {t : Fin V'.rank → D.host.E} (ht : t ∈ scaleLat ((D.host.AAbar * D.host.AA⁻¹) ^ (i + 1)) Λ') :
    ∀ e ∈ D.host.AAbar, ∀ s ∈ scaleLat ((D.host.AAbar * D.host.AA⁻¹) ^ i) Λ,
      (gen V' V α e t s : WO (negSp V') V) ∈ latO (negSp V') V (Λ' : Set _) (Λ : Set _) P := by
  unfold scaleLat at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨β', hβ', x, hx, rfl⟩ := ht
    intro e he s hs
    unfold scaleLat at hs
    induction hs using Submodule.span_induction generalizing e with
    | mem s hs =>
      obtain ⟨β, hβ, y, hy, rfl⟩ := hs
      have hk : e * β * star β' ∈ D.host.AA := by
        rw [AA_eq i]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul he hβ) (starLE_pow starLE_b (i + 1) β' hβ')
      have eq : (gen V' V α e (β' • x) (β • y) : WO (negSp V') V) = gen (negSp V') V α (-(e * β * star β')) x y := by
        rw [gen_negSp, neg_neg, adelicHomHermitianRankOneMap_smul_source, adelicHomHermitianRankOneMap_smul_target]
        exact gen_congr α fun _ _ => by ring
      rw [eq]
      exact AddSubgroup.subset_closure ⟨α, hα, hαP, _, fi_neg hk, x, hx, y, hy, rfl⟩
    | zero => rw [adelicHomHermitianRankOneMap_zero_target]; exact zero_mem _
    | add s s' _ _ h h' => rw [adelicHomHermitianRankOneMap_add_target]; exact add_mem (h e he) (h' e he)
    | smul c s _ h =>
      rw [smul_int_eq, adelicHomHermitianRankOneMap_smul_target]
      exact h _ (fi_mul_int he c)
  | zero => intro e _ s _; rw [adelicHomHermitianRankOneMap_zero_source]; exact zero_mem _
  | add t t' _ _ h h' => intro e he s hs; rw [adelicHomHermitianRankOneMap_add_source]; exact add_mem (h e he s hs) (h' e he s hs)
  | smul c t _ h =>
    intro e he s hs
    rw [smul_int_eq, adelicHomHermitianRankOneMap_smul_source]
    exact h _ (fi_mul_star_int he c) s hs
end GlobalTheory.LatExchPf
