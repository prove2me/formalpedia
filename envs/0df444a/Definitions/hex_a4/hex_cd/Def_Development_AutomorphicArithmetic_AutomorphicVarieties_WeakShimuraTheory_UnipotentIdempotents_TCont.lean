-- Prove2me | Definitions.hex_a4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_TCont
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_TCont
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T11:19:37.862429+00:00
-- url     : https://prove2.me/theorems/a4cd3c27-2c28-5905-884f-30a451117a0c
-- title:
--   TCont
-- statement:
--   Definitions and structural lemmas for TCont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/TCont.lean

import Definitions.hex_1a.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_IsAlgClosureField
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2f.hex_47.Thm_Formalism_BehrendSets_E4_residue
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_bd.Thm_Formalism_HermitianLatticeCounting_Final_S8_residue
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_27.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_IsCuspParam_unr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4b.hex_0a.Thm_GlobalTheory_KeyFam_GeomInt_away
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_Mem_Top_LayOfCore_fin
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_SpreadGeneric_Near_away
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_SqZero_IsLieBasisOver_away
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_ThetaConj_GalRel_bar
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.GalOfCusp
namespace UpperTheory.V.Ws.Lk
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}
theorem K_le (T : Tower D) : T.K ≤ T.L := by
  rw [T.hL]
  exact le_sup_right
abbrev toQ {Γ : Type} [Group Γ] (χ : Γ →* c.Oˣ) : Γ →* (PadicAlgCl l)ˣ := W.pushCh (algebraMap c.O (PadicAlgCl l)) χ
structure Pre (T : Tower D) where
  κ₀ : G T.K Ω →* (PadicAlgCl l)ˣ
  γ : G ℚ Ω →* (PadicAlgCl l)ˣ
  β : G T.K Ω →* (PadicAlgCl l)ˣ
  t : G T.K Ω →* Multiplicative ℤ_[l]
  κ₀_open : IsOpen (κ₀.ker : Set (G T.K Ω))
  κ₀_ord : ∃ m : ℕ, l.Coprime m ∧ κ₀ ^ m = 1
  κ₀_conj : ∀ σ ∉ T.K.fixingSubgroup, ∀ s s' : G T.K Ω, resQ T.K s' = σ * resQ T.K s * σ⁻¹ →
    (∃ m : ℕ, l.Coprime m ∧ D.ψ (resQ T.K s) ^ m = 1) →
    κ₀ s * κ₀ s' * toQ (D.om ^ (D.e + 3) * D.ξ * D.ψ) (resQ T.K s) = 1
  κ₀_unr : ∀ A, Raw.Away D.S A → Ine (F := T.K) A ≤ κ₀.ker
  γ_cont : Continuous γ
  γ_red : ∀ g, ‖(γ g : PadicAlgCl l) - 1‖ < 1
  γ_sq : ∀ g, γ g ^ 2 * toQ D.om g = cycBar ℚ Ω l g
  γ_ker : (cycZ ℚ Ω l).ker ≤ γ.ker
  β_cont : Continuous β
  t_cont : Continuous t
  β_t : t.ker ≤ β.ker
  β_red : ∀ s, ‖(β s : PadicAlgCl l) - 1‖ < 1
  conj : ∀ σ ∉ T.K.fixingSubgroup, ∀ s s' : G T.K Ω, resQ T.K s' = σ * resQ T.K s * σ⁻¹ → β s * β s' = 1 ∧ t s * t s' = 1
  t_unr : ∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → Ine (F := T.K) A ≤ t.ker
  cyc : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∃ (b : ℤ) (k : ℕ), 0 < k ∧ Odd b ∧ ∀ s ∈ Ine (F := T.K) A,
    (β s ^ 2 * cycBar T.K Ω l s ^ (-b)) ^ k = 1
namespace Pre
variable {T : Tower D} (P : Pre T)
def βL : G T.L Ω →* (PadicAlgCl l)ˣ := P.β.comp (resLe (K_le T))
def tL : G T.L Ω →* Multiplicative ℤ_[l] := P.t.comp (resLe (K_le T))
def κ : G T.L Ω →* (PadicAlgCl l)ˣ :=
  P.κ₀.comp (resLe (K_le T)) * (P.γ.comp (resQ T.L))⁻¹ ^ (D.e + 4) * P.βL ^ (D.e % 2)
end Pre
structure QCh (T : Tower D) where
  κ : G T.L Ω →* (PadicAlgCl l)ˣ
  β : G T.L Ω →* (PadicAlgCl l)ˣ
  t : G T.L Ω →* Multiplicative ℤ_[l]
  κ_cont : Continuous κ
  β_cont : Continuous β
  t_cont : Continuous t
  β_t : t.ker ≤ β.ker
  β_red : ∀ g, ‖(β g : PadicAlgCl l) - 1‖ < 1
  conj : ∀ σ ∉ T.K.fixingSubgroup, ∀ g g' : G T.L Ω, resQ T.L g' = σ * resQ T.L g * σ⁻¹ →
    κ g * κ g' * toQ D.th (resQ T.L g) * cycBar T.L Ω l g ^ 3 = 1 ∧ β g * β g' = 1 ∧ t g * t g' = 1
  t_unr : ∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → Ine (F := T.L) A ≤ t.ker
  unr : ∀ A, Raw.Away D.S A → Ine (F := T.L) A ≤ κ.ker
  tame : ∃ m : ℕ, l.Coprime m ∧ ∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → ∀ g ∈ Ine (F := T.L) A, κ g ^ m = 1
  mu : ∀ (g : G T.L Ω) (a : ℕ), g ^ l ^ a ∈ (commutator (G T.L Ω)).topologicalClosure → κ g = 1 ∧ t g = 1
  cyc : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∃ (a b : ℤ) (k : ℕ), 0 < k ∧ Odd b ∧ ∀ g ∈ Ine (F := T.L) A,
    (κ g * cycBar T.L Ω l g ^ (-a)) ^ k = 1 ∧ (β g ^ 2 * cycBar T.L Ω l g ^ (-b)) ^ k = 1
structure OCh (T : Tower D) (c' : Coef l) (h : c.O ≤ c'.O) where
  κ : G T.L Ω →* c'.Oˣ
  β : G T.L Ω →* c'.Oˣ
  t : G T.L Ω →* Multiplicative ℤ_[l]
  κ_cont : AdicCont (maximalIdeal c'.O) fun g => (κ g : c'.O)
  β_cont : AdicCont (maximalIdeal c'.O) fun g => (β g : c'.O)
  t_cont : Continuous t
  β_t : t.ker ≤ β.ker
  β_red : ∀ g, residue c'.O (β g) = 1
  conj : ∀ σ ∉ T.K.fixingSubgroup, ∀ g g' : G T.L Ω, resQ T.L g' = σ * resQ T.L g * σ⁻¹ →
    (κ g * κ g' : c'.O) * inc h (D.th (resQ T.L g)) * chiO T.L Ω l c'.O g ^ 3 = 1 ∧ β g * β g' = 1 ∧ t g * t g' = 1
  t_unr : ∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → Ine (F := T.L) A ≤ t.ker
  unr : ∀ A, Raw.Away D.S A → Ine (F := T.L) A ≤ κ.ker
  tame : ∃ m : ℕ, l.Coprime m ∧ ∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → ∀ g ∈ Ine (F := T.L) A, κ g ^ m = 1
  mu : ∀ (g : G T.L Ω) (a : ℕ), g ^ l ^ a ∈ (commutator (G T.L Ω)).topologicalClosure → κ g = 1 ∧ t g = 1
  cyc : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∃ (a b : ℤ) (k : ℕ), 0 < k ∧ Odd b ∧ ∀ g ∈ Ine (F := T.L) A,
    (κ g * chiO T.L Ω l c'.O g ^ (-a)) ^ k = 1 ∧ (β g ^ 2 * chiO T.L Ω l c'.O g ^ (-b)) ^ k = 1
def OCh.cb {T : Tower D} {c' : Coef l} {h : c.O ≤ c'.O} (X : OCh T c' h) (i : Fin 4) : G T.L Ω →* (ResidueField c'.O)ˣ :=
  W.pushCh (residue c'.O) (X.κ * W.pushCh (inc h) ((chi D T.pr i).comp (resQ T.L)))
structure SetD (T : Tower D) where
  s : W.HidaSetting l T.L Ω
  e : W.Vl l T.L ≃ T.ι
  hA : ∀ v : W.Vl l T.L, s.A v = T.pl (e v)
  fin : s.S.Finite
  away : ∀ (A : ValuationSubring Ω) (v : W.Plc (W.Lp T.L)), IsPlaceOver A v → v ∉ s.S → Raw.Away D.S A
  away0 : Raw.Away D.S (s.A s.v0)
  eq0 : ∀ g ∈ Dec (F := T.L) (s.A s.v0), ∀ i j, Raw.bar (chi D T.pr i) (resQ T.L g) = Raw.bar (chi D T.pr j) (resQ T.L g)
  om0 : ∃ g ∈ Dec (F := T.L) (s.A s.v0), Raw.bar D.om (resQ T.L g) ≠ 1
  cc : ∃ σ ∉ T.K.fixingSubgroup, ∀ g g' : G T.L Ω, W.resP T.L Ω g' = s.c * W.resP T.L Ω g * s.c⁻¹ →
    resQ T.L g' = σ * resQ T.L g * σ⁻¹
end UpperTheory.V.Ws.Lk
end


