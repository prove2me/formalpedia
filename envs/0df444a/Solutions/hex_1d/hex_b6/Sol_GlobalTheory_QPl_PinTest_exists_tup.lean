-- Prove2me | solution 1 for GlobalTheory.QPl.PinTest.exists_tup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:38:41.061007+00:00
-- url     : https://prove2.me/submissions/e1580f37-6150-49a6-b410-944ac970871a

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDoubleDescentRanksOneThreeFive
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToOneSpherical
import Definitions.hex_4b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntIndFromCols
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_8d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatEqMul
import Definitions.hex_6b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAllStatement
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_InfiniteQAtOfIs
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_21.hex_a0.Thm_Formalism_BasicNotions_Host_MuCond_even_im_hermitian_sub
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_1b.hex_1c.Thm_Formalism_L2_Theta_resEta_mul
import Theorems.hex_68.hex_09.Thm_Formalism_L2_Theta_resEta_parity
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_0a.hex_26.Thm_GlobalTheory_CharVal_MaxV_mul
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_5f.hex_81.Thm_GlobalTheory_HalfPeriodTheta_even_im_hermitian_sub
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_16.hex_42.Thm_GlobalTheory_Mem_Col2_Reads_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_ad.hex_20.Thm_GlobalTheory_QPl_Model_even_im_hermitian_sub
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_87.hex_16.Thm_GlobalTheory_RawLift_exists_hecke_resEta
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_RootEx_Radical_Uni_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_18.hex_3c.Thm_GlobalTheory_ThetaConj_CjF_mul
import Theorems.hex_89.hex_d2.Thm_GlobalTheory_ThetaConj_Comm_mul
import Theorems.hex_3d.hex_41.Thm_GlobalTheory_Unf_Inhab_even_im_hermitian_sub
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_Unf_Inhab_exists_weil
import Theorems.hex_34.hex_55.Thm_GlobalTheory_Unf_Inhab_nonempty_volM
import Theorems.hex_21.hex_fc.Thm_GlobalTheory_Unf_Inhab_nonempty_volU
import Theorems.hex_d1.hex_15.Thm_GlobalTheory_VacuumMove_even_im_hermitian_sub
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.PinTest
open GlobalTheory.QPl.Model
variable {D : D7} {c : Comm D} {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle}
namespace GlobalTheory.QPl.PinTest
theorem _root_.solution (hψ : IsStdChar D c.ψ (-1)) (t₀ : Tup c) (hp : ∀ j, j ≤ D.R.m → (c.X j).rank % 2 = (c.X 0).rank % 2) :
    ∃ (χ : ℕ → (AE D)ˣ →* Circle) (t : Tup c), (∀ j, Continuous (χ j)) ∧ (∀ j, Nonempty (Unique (t.Ch j))) ∧
      (∀ j, j < D.R.m → IsWeilDatumO c.ψ _ _ (χ j) (χ j) (t.kom j)) ∧
      (∀ j σ h, ∃ χz : (AE D)ˣ →* Circle, (t.sBF j (σ + 1) h).χV = χ j * χz ∧ (t.sBF j (σ + 1) h).χW = χ j ∧
        (t.sFB j σ h).χV = χ (j + 1) ∧ (t.sFB j σ h).χW = χ (j + 1) * χz) ∧ ∀ j h, (t.sBF j 0 h).χW = χ j := by
  obtain ⟨χ, a1, a2⟩ := GlobalTheory.RawLift.exists_hecke_resEta D (c.X 0).rank
  obtain ⟨η, b1, b2⟩ := GlobalTheory.RawLift.exists_hecke_resEta D 1
  have c1 : IsHeckeChar D (χ * η) := ⟨a1.1.mul b1.1, fun x => by rw [MonoidHom.mul_apply, a1.2, b1.2, mul_one]⟩
  have c2 := resEta_mul a2 b2
  have hk : ∀ j, ∃ o : Om (c.X j) (c.X (j + 1)), j < D.R.m → IsWeilDatumO c.ψ _ _ χ χ o := fun j => by
    by_cases hj : j < D.R.m
    · have := hp j (by omega)
      have := hp (j + 1) (by omega)
      obtain ⟨o, w⟩ := Inhab.exists_weil hψ (c.X j) (c.X (j + 1)) a1 a1 (resEta_parity a2 (by omega)) (resEta_parity a2 (by omega))
      exact ⟨o, fun _ => w⟩
    · exact ⟨t₀.kom j, fun h => absurd h hj⟩
  have hB : ∀ j ρ h, ∃ s : StepBF c.ψ (c.B j ρ h) (c.J j ρ h), s.χV = χ * η ∧ s.χW = χ := fun j ρ h => by
    have := hp j (by omega)
    have := hp (j + 1) (by omega)
    have r1 := (c.bes j ρ h).o.rank_add
    have r2 := (c.bes j ρ h).line.1
    have p1 := Inhab.even_im_hermitian_sub (c.bes j ρ h).d
    have p2 := Inhab.even_im_hermitian_sub (c.jac j ρ h).d
    obtain ⟨o₁, w₁⟩ := Inhab.exists_weil hψ (c.V j) (c.V (j + 1)) c1 a1 (resEta_parity c2 (by omega)) (resEta_parity a2 (by omega))
    obtain ⟨o₁', w₁'⟩ := Inhab.exists_weil hψ (c.bes j ρ h).V₀ (c.X (j + 1)) c1 a1 (resEta_parity c2 (by omega))
      (resEta_parity a2 (by omega))
    exact ⟨⟨_, _, o₁, o₁', w₁, w₁', (Inhab.nonempty_vol _).some, (Inhab.nonempty_volM _ _ _).some,
      (Inhab.nonempty_volM _ _ _).some, (Inhab.nonempty_volU _ _).some⟩, rfl, rfl⟩
  have hF : ∀ j σ h, ∃ s : StepFB c.ψ (c.J j (σ + 1) h) (c.B (j + 1 + 1) σ (idx_step h)), s.χV = χ ∧ s.χW = χ * η := fun j σ h => by
    have := hp (j + 1) (by omega)
    have := hp (j + 1 + 1) (by omega)
    have r1 := (c.bes (j + 1 + 1) σ (idx_step h)).o.rank_add
    have r2 := (c.bes (j + 1 + 1) σ (idx_step h)).line.1
    have p1 := Inhab.even_im_hermitian_sub (c.bes (j + 1 + 1) σ (idx_step h)).d
    have p2 := Inhab.even_im_hermitian_sub (c.jac j (σ + 1) h).d
    obtain ⟨o₁, w₁⟩ := Inhab.exists_weil hψ (c.V (j + 1)) (c.V (j + 1 + 1)) a1 c1 (resEta_parity a2 (by omega))
      (resEta_parity c2 (by omega))
    obtain ⟨o₁', w₁'⟩ := Inhab.exists_weil hψ (c.X (j + 1)) (c.bes (j + 1 + 1) σ (idx_step h)).V₀ a1 c1 (resEta_parity a2 (by omega))
      (resEta_parity c2 (by omega))
    exact ⟨⟨_, _, o₁, o₁', w₁, w₁', (Inhab.nonempty_vol _).some, (Inhab.nonempty_volM _ _ _).some,
      (Inhab.nonempty_volM _ _ _).some, (Inhab.nonempty_volU _ _).some⟩, rfl, rfl⟩
  choose kom hkom using hk
  choose sBF B1 B2 using hB
  choose sFB F1 F2 using hF
  exact ⟨fun _ => χ, { t₀ with
      kom := kom, sBF := sBF, sFB := sFB, Ch := fun _ => Unit, fin := fun _ => inferInstance, dd := fun _ _ _ => 0, e := fun _ _ => 0
      eT := fun _ _ _ => 0, rd := fun _ _ _ _ _ => 0 }, fun _ => a1.1, fun _ => ⟨(inferInstance : Unique Unit)⟩, hkom,
    fun j σ h => ⟨η, B1 _ _ _, B2 _ _ _, F1 _ _ _, F2 _ _ _⟩, fun j h => B2 _ _ _⟩
end GlobalTheory.QPl.PinTest
