-- Prove2me | solution 1 for GlobalTheory.CarrierGap.pinAt_oneG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:59.117496+00:00
-- url     : https://prove2.me/submissions/fd7e4534-b828-48d1-aad3-635c7cbaabad

import Mathlib
import Definitions.hex_81.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSConclusion
import Definitions.hex_7a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXVIndepP
import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_8e.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsCC
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
import Definitions.hex_7d.hex_6c.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_RealObjInInfinityXJsz
import Definitions.hex_92.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinalP
import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsFD
import Definitions.hex_97.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsGV
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermRepUnram
import Definitions.hex_25.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KFinDenseMain
import Definitions.hex_7d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RhsWLimOfLeaves
import Definitions.hex_26.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CarrierNeedsFromD
import Definitions.hex_52.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OffK0Closed
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_CarrierGap_ccOne_neG
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_7e.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_PSC_PSV_map
import Theorems.hex_6f.hex_a1.Thm_Formalism_FourierDecayAlt_P_Dx3_integrand_aesm
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_f0.hex_56.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_a6.hex_b5.Thm_Formalism_FourierDecayAlt_P_orbital_integral_converges
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_40.hex_b0.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_cutAt_holds
import Theorems.hex_59.hex_0f.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_gB_mem
import Theorems.hex_a2.hex_25.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_gf_B
import Theorems.hex_40.hex_08.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_haarTr_holds
import Theorems.hex_65.hex_c9.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_mono_B
import Theorems.hex_e7.hex_fe.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_muN_eq_haarLie
import Theorems.hex_1b.hex_01.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_muWc_eq
import Theorems.hex_59.hex_f4.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_orbQuot_exists
import Theorems.hex_a4.hex_1a.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_pinAt
import Theorems.hex_b7.hex_b6.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_quotTr_holds
import Theorems.hex_62.hex_d3.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_relStab_of_relevant
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_f4.hex_63.Thm_Formalism_L2_SG_Pf_LocJEq_integrand_aesm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_eb.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_integrand_aesm
import Theorems.hex_d3.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_integrand_aesm
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinTor
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.L2.S.Pv.AmpNZTie
open Formalism.BasicNotions Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.BaseOf Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {θ : ℝ} (C : Choice X θ) (hB : WuBessel C)
open GlobalTheory GlobalTheory.CarrierGap
open Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.CarrierT Formalism.L2.SG.Pf.BaseOf
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow] [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG]
namespace GlobalTheory.CarrierGap
theorem _root_.solution (hJ : CompanionTheory.Lime.BM.UniqGap) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT C0 : ℝ}
    (hCl : 1000 ≤ Cl) (hH0 : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (u u' : D.what₂.Word) (τ : D.what₂.Tau)
    (hTT : HypTT D u u') (hW : GoodW D τ u u' θ (locW C u u' τ)) (hA : GoodS D (lamD D τ) (locS hB u u' τ))
    (hT : 0 < Tr D u) (hT' : 0 < Tr D u') (a b : X.B.H (vOf X τ)) (ξ : X.Vloc u (vOf X τ)) (ξ' : X.Vloc u' (vOf X τ))
    (hpin1 : CoefPin hB u u' τ a b ξ ξ' 1) (hscl : sclOf hB u u' τ ≠ 0) (hcO : cOf hB u τ ≠ 0) (A₀ : ℝ)
    (hA₀ : Formalism.FourierDecayAlt.P.orbital_integral_converges.choose * ((D.R.rS : ℝ) + 1) ^ 2 *
      ((D.R.rS : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) + 1) ≤ A₀)
    (hCC : Formalism.FourierDecayAlt.B.InCC A₀ 1
      (fcAt C u u' τ a b ξ ξ' (ccOneG C hB hJ large₂ hCl hH0 u u' τ hTT hW hA hT hT' a b ξ ξ' hpin1 hscl)))
    (γ : Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) (μRv ν : Measure (Formalism.REAL.UJ (X.B.I.ε (vOf X τ))))
    (hP : PinHypAt C u u' τ γ μRv ν) :
    (haveI := FiniteDimensional.complete ℂ (X.Vloc u (vOf X τ));
      Jv ν (X.Wloc u (vOf X τ)) (X.Wloc u' (vOf X τ)) γ) =
      Formalism.FourierDecayAlt.D.orbJ (baseOf X C u u' (vOf X τ)) (trG (Qc X C (vOf X τ)) (Qic X C (vOf X τ)) γ)
        (μRv.map (fun x => Matrix.of.symm (trG (Qc X C (vOf X τ)) (Qic X C (vOf X τ)) x)))
        (fcAt C u u' τ a b ξ ξ' (ccOneG C hB hJ large₂ hCl hH0 u u' τ hTT hW hA hT hT' a b ξ ξ' hpin1 hscl)) := by
  set cc := ccOneG C hB hJ large₂ hCl hH0 u u' τ hTT hW hA hT hT' a b ξ ξ' hpin1 hscl with hcc
  have hc0 : cc ≠ 0 := ccOne_neG C hB hJ large₂ hCl hH0 u u' τ hTT hW hA hT hT' a b ξ ξ' hpin1 hscl hcO
  have hκ := (ampVec_carrierG hJ large₂ hCl hH0 hB u u' τ hTT hW hA hT hT' a b ξ ξ' 1 hpin1 hscl).choose_spec
  obtain ⟨h0, h1, hN⟩ := (muN_eq_haarLie D.R.k D.R.rS).choose_spec
  have hCut := cutAt_holds C u u' τ a b ξ ξ' cc A₀ hA₀ hCC
  obtain ⟨hGv, hMono, hRel, hH, hQ⟩ := id hP
  have hLz := (toBessel D τ u u' θ (locW C u u' τ) (lamD D τ) (locS hB u u' τ) hW hA hT hT').hz
  have hLz' := (toBessel D τ u u' θ (locW C u u' τ) (lamD D τ) (locS hB u u' τ) hW hA hT hT').hz'
  have hWc := muWc_eq C u τ hLz.1 hLz.2
  have hWc' := muWc_eq C u' τ hLz'.1 hLz'.2
  have hH' := haarTr_holds C u u' τ γ μRv hH
  obtain ⟨νB, hq⟩ := orbQuot_exists (toBessel D τ u u' θ (locW C u u' τ) (lamD D τ) (locS hB u u' τ) hW hA hT hT')
    (gB_mem C u τ γ) hH'
  have hcell : Formalism.MainNotions.S.Pv.AmpDD.CellData
      (toBessel D τ u u' θ (locW C u u' τ) (lamD D τ) (locS hB u u' τ) hW hA hT hT')
      (locW C u u' τ).μG (gB C τ γ) (muRB C τ μRv) (ν.map (Formalism.L2.SG.Pf.LocJEq.Smap C τ γ)) νB :=
    ⟨gB_mem C u τ γ, gf_B C u u' τ γ hGv, mono_B C u u' τ γ hMono,
      relStab_of_relevant C hB u u' τ hW hA hT hT' γ hRel, hH', hq, quotTr_holds C u u' τ γ μRv ν hH hQ⟩
  have hpinAt := pinAt C hB u u' τ hW hA hT hT' a b ξ ξ' cc hc0 _ hκ.1 hκ.2 _ h0 h1 hN hWc hWc' hcO hscl γ μRv ν νB
    hcell (Formalism.L2.SG.Pf.LocJEq.integrand_aesm C hB u u' τ γ ν) (hCut γ μRv ν hP)
  rw [hpinAt]
  have e : lamPl (cOf hB u τ) (sclOf hB u u' τ)
      (ampVec_carrierG hJ large₂ hCl hH0 hB u u' τ hTT hW hA hT hT' a b ξ ξ' 1 hpin1 hscl).choose D θ
      (muN_eq_haarLie D.R.k D.R.rS).choose * cc⁻¹ = 1 := by
    rw [hcc]; exact mul_inv_cancel₀ hc0
  rw [e, one_smul]
end GlobalTheory.CarrierGap
