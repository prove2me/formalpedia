-- Prove2me | Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T15:13:18.1781+00:00
-- url     : https://prove2.me/theorems/e5d7dc77-60d9-5a87-8e59-41d3b6207c52
-- title:
--   Fixed Integers Is Unit Of Not Mem Prime Span
-- statement:
--   Definitions and structural lemmas for Fixed Integers Is Unit Of Not Mem Prime Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/FixedIntegersIsUnitOfNotMemPrimeSpan.lean

import Definitions.hex_d7.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FrobeniusCompatInclusion
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_6d.hex_54.Thm_Formalism_ELL_QuadraticDifferenceHypotheses_expand
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_87.hex_cd.Thm_Formalism_FourierDecayAlt_P_ChebyshevExtremalPolynomials_sharp
import Theorems.hex_67.hex_80.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_coeffs
import Theorems.hex_8c.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_expand
import Theorems.hex_16.hex_5a.Thm_Formalism_FourierDecayAlt_P_FreeActionExpansion_expand
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_01.hex_1f.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_expand
import Theorems.hex_f6.hex_3e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Gs
import Theorems.hex_54.hex_c9.Thm_Formalism_FourierDecayAlt_P_PBA_expand
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_7b.hex_a5.Thm_Formalism_HermitianLattices_Ext_L3_HU_Cell_expand
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_9b.hex_7e.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_MinorDeterminantBasis_expand
import Theorems.hex_a0.hex_3d.Thm_Formalism_L2_Col_FrameAt_expand
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_a2.hex_e4.Thm_Formalism_L2_G_Triv_expand
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_0a.hex_96.Thm_Formalism_L2_SG_Pf_LatEx_coeffs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_f6.hex_79.Thm_Formalism_MainNotions_TestSideCounting_expand
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_83.hex_1d.Thm_GlobalTheory_ConjNorm_Line_expand
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_67.hex_b3.Thm_GlobalTheory_NRows_Inputs_ser
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_e1.hex_f3.Thm_GlobalTheory_ThetaLine_expand
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_27.hex_09.Thm_PI_ComplexConjugateDerivative_expand
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_17.hex_05.Thm_PI_SlopeSteps_expand
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_33.hex_27.Thm_PI_UnitaryGroupMassFormula_UsCompose_expand
import Theorems.hex_10.hex_37.Thm_PI_Witt_expand
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand
import Theorems.hex_e6.hex_20.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_expand
import Theorems.hex_16.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalPerpBasis_expand
import Theorems.hex_e9.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_expand
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col
namespace UpperTheory.Kd.C7
def FixedIntegersIsUnitOfNotMemPrimeSpan : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ x : R0 A, x ∉ Ideal.span {(l : R0 A)} → IsUnit x
def FixedIntegersMonicHasRootModPrime : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ P : Polynomial (R0 A), P.Monic → 0 < P.natDegree → ∃ x : R0 A, P.eval x ∈ Ideal.span {(l : R0 A)}
def SFrobEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → (∃ fr ∈ Dec (F := ℚ) A, IsFrob A l fr ∧ cycBar ℚ Ω l fr = 1) ∧ (∀ σ ∈ Dec (F := ℚ) A, ∀ σ' ∈ Dec (F := ℚ) A, IsFrob A l σ → IsFrob A l σ' → σ⁻¹ * σ' ∈ Ine (F := ℚ) A) ∧ ∀ u : ℤ_[l]ˣ, ∃ s ∈ Ine (F := ℚ) A, cycZ ℚ Ω l s = u
def SFixAbs : Prop :=
  ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R] (σ : R ≃+* R), FrobLift R p σ → ∀ x : R, σ x = x → ∃ z : ℤ_[p], algebraMap ℤ_[p] R z = x
def SFrEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ j : Ω →+* Qbar l, (∀ x ∈ A, ‖j x‖ ≤ 1) → Nonempty (Fr l A j)
def SBasEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (c : Coef l), Nonempty (Bas c) ∧ ∀ β : Bas c, (∀ i, ‖β.val i‖ ≤ 1) ∧ (∀ (n : ℕ) (x : Fin β.d → ℤ_[l]), Cg n (∑ i, β.val i * algebraMap ℤ_[l] (PadicAlgCl l) (x i)) 0 → ∀ i, (l : ℤ_[l]) ^ n ∣ x i) ∧ (∀ (n : ℕ) (x : c.O), Cg n (x : PadicAlgCl l) 0 → ∃ y : c.O, x = (l : c.O) ^ n * y) ∧ ∀ x : Qbar l, x ∈ c.O → ‖x‖ = 1 → x⁻¹ ∈ c.O
def SGenEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∃ (g : ℕ) (hg : ¬ l ∣ g), 2 ≤ g ∧ ∀ (r : ℕ) (x : (ZMod (l ^ r))ˣ), x ∈ Subgroup.zpowers (un g hg r)
def SUniq : Prop :=
  ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ → ∀ (h : PowerSeries R) (c m₀ : ℕ), (∀ m, m₀ ≤ m → LC p m (m - c) (PowerSeries.map (((σ.symm : R ≃+* R) : R →+* R) ^ m) h) 0) → h = 0
def SWD : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j), ∀ ζ : ℕ → Ω, Roots l ζ → ∀ m, 1 ≤ m → ∀ P : Polynomial (R0 A), (pv P (ζ m) = 0 → ev Φ.R l m (Φ.ser P) = 0) ∧ ((pv P (ζ m) ∈ A ∧ pv P (ζ m) ≠ 0 ∧ (pv P (ζ m))⁻¹ ∈ A) → IsUnit (Φ.ser P))
def SPolyEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ ζ : ℕ → Ω, Roots l ζ → ∀ m, ∀ u ∈ A, (∀ s ∈ Hm l A m, s u = u) → ∃ P : Polynomial (R0 A), pv P (ζ m) = u
def SDlogCmp : Prop :=
  ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] (m n N : ℕ), 1 ≤ m → ∀ F g w : PowerSeries R, IsUnit F → IsUnit g → IsUnit w → LC p m N F (g * w ^ p ^ n) → LC p m (min n (min (m - 1) N)) (dl F) (dl g)
def SKumTriv : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ ζ : ℕ → Ω, Roots l ζ → ∀ m n, n ≤ m → ∀ u : Ω, u ≠ 0 → (∀ s ∈ Hm l A m, KumVal (l := l) n (ζ n) u s 0) → ∃ v : Ω, v ^ l ^ n = u ∧ ∀ s ∈ Hm l A m, s v = v
def SKumAlg : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ ζ : ℕ → Ω, Roots l ζ → ∀ m n, n ≤ m → ∀ s ∈ Hm l A m, (∀ (u u' : Ω) (k k' : ZMod (l ^ n)), KumVal (l := l) n (ζ n) u s k → KumVal (l := l) n (ζ n) u' s k' → KumVal (l := l) n (ζ n) (u * u') s (k + k') ∧ KumVal (l := l) n (ζ n) u⁻¹ s (-k) ∧ ∀ a : ℕ, KumVal (l := l) n (ζ n) (u ^ a) s (a * k)) ∧ (∀ (u : Ω) (k : ZMod (l ^ n)) (n' : ℕ), n' ≤ n → u ≠ 0 → KumVal (l := l) n (ζ n) u s k → KumVal (l := l) n' (ζ n') u s (k.val : ZMod (l ^ n'))) ∧ ∀ (u : Ω) (k : ZMod (l ^ n)) (t : G ℚ Ω), KumVal (l := l) n (ζ n) (t⁻¹ u) s k → KumVal (l := l) n (ζ n) u (t * s * t⁻¹) (((cycMod ℚ Ω l n t : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) * k)
def SPresMono : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ (Z Z' : Sy Ω l) (m n n' : ℕ) (P : Fin β.d → Polynomial (R0 A)), n' ≤ n → (∀ s ∈ Hm l A m, Cg n' (Z m s 1) (Z' m s 1)) → BPres β A ζ Z m n P → BPres β A ζ Z' m n' P
def SPresDl : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j) (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ (Z : Sy Ω l) (m n : ℕ), 1 ≤ m → ∀ P P' : Fin β.d → Polynomial (R0 A), BPres β A ζ Z m n P → BPres β A ζ Z m n P' → ∀ i, (∃ Q : Polynomial (R0 A), (pv Q (ζ m) ∈ A ∧ pv Q (ζ m) ≠ 0 ∧ (pv Q (ζ m))⁻¹ ∈ A) ∧ pv (P i) (ζ m) = pv (P' i) (ζ m) * pv Q (ζ m) ^ l ^ n) ∧ LC l m (min n (m - 1)) (dl (Φ.ser (P i))) (dl (Φ.ser (P' i)))
def SRepUniq : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j) (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ (Z Z' : Sy Ω l) (D D' : Fin β.d → PowerSeries Φ.R), Rep Φ β ζ Z D → Rep Φ β ζ Z' D' → (∀ m, ∀ s ∈ Hm l A m, Z m s 1 = Z' m s 1) → D = D'
def SConj : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (Z : Sy Ω l), IwI c A Z → ∀ m, ∀ s ∈ Hm l A m, ∀ t ∈ Ine (F := ℚ) A, t * s * t⁻¹ ∈ Hm l A m ∧ ∀ x, Z m (t * s * t⁻¹) x = Z m s (x * (cycMod ℚ Ω l m t)⁻¹)
def SPresTr : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ Z : Sy Ω l, IwI c A Z → ∀ (b : ℕ) (hb : ¬ l ∣ b) (m n : ℕ) (P : Fin β.d → Polynomial (R0 A)), BPres β A ζ Z m n P → BPres β A ζ (fun r s x => (b : Qbar l) * tr b hb Z r s x) m n (fun i => Polynomial.expand (R0 A) b (P i))
def SNormGal : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ Z : Sy Ω l, IwI c A Z → ∀ m n, 1 ≤ n → n ≤ m → ∀ P P' : Fin β.d → Polynomial (R0 A), BPres β A ζ Z (m + 1) n P → BPres β A ζ Z m n P' → ∀ i, ∃ Q : Polynomial (R0 A), (pv Q (ζ m) ∈ A ∧ pv Q (ζ m) ≠ 0 ∧ (pv Q (ζ m))⁻¹ ∈ A) ∧ ∏ x ∈ (Finset.univ.filter fun x : (ZMod (l ^ (m + 1)))ˣ => red l m x = 1), pv (P i) (ζ (m + 1) ^ (x : ZMod (l ^ (m + 1))).val) = pv (P' i) (ζ m) * pv Q (ζ m) ^ l ^ (n - 1)
def SNormLev : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j), ∀ ζ : ℕ → Ω, Roots l ζ → ∀ (m : ℕ) (hm : 1 ≤ m) (P Q : Polynomial (R0 A)), ∏ x ∈ (Finset.univ.filter fun x : (ZMod (l ^ (m + 1)))ˣ => red l m x = 1), pv P (ζ (m + 1) ^ (x : ZMod (l ^ (m + 1))).val) = pv Q (ζ m) → nrm l m hm (ev Φ.R l (m + 1) (Φ.ser P)) = ev Φ.R l m (Φ.ser Q)
def SExact : Prop :=
  ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ → (∀ x : R, x ∉ Ideal.span {(p : R)} → IsUnit x) → ∀ (g : ℕ → PowerSeries R) (c m₀ : ℕ), (∀ m, m₀ ≤ m → IsUnit (g m)) → (∀ (m : ℕ) (hm : 1 ≤ m), m₀ ≤ m → ∃ w : PowerSeries R, IsUnit w ∧ nrm p m hm (ev R p (m + 1) (g (m + 1))) = ev R p m (g m * w ^ p ^ (m - c))) → ∃ f : PowerSeries R, IsUnit f ∧ ∀ m, 1 ≤ m → m₀ ≤ m → ∀ N : ℕ, ∃ w : PowerSeries R, IsUnit w ∧ LC p m N (PowerSeries.map (((σ.symm : R ≃+* R) : R →+* R) ^ m) f) (g m * w ^ p ^ (m - c))
def SRepEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j) (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ Z : Sy Ω l, IwI c A Z → HasPres β A ζ Z → ∃ D, Rep Φ β ζ Z D
def SRepAdd : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j) (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → (∀ (Z Z' : Sy Ω l) (D D' : Fin β.d → PowerSeries Φ.R), Rep Φ β ζ Z D → Rep Φ β ζ Z' D' → Rep Φ β ζ (fun r s x => Z r s x + Z' r s x) (D + D')) ∧ ∀ Z : Sy Ω l, (∀ m, ∀ s ∈ Hm l A m, Z m s 1 = 0) → Rep Φ β ζ Z 0
def SRepSmul : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j) (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ (Z : Sy Ω l) (D : Fin β.d → PowerSeries Φ.R) (b : c.O), Rep Φ β ζ Z D → Rep Φ β ζ (fun r s x => (b : PadicAlgCl l) * Z r s x) (Φ.act (β.mat b) D)
def SRepTr : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j) (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ Z : Sy Ω l, IwI c A Z → ∀ (b : ℕ) (hb : ¬ l ∣ b) (D : Fin β.d → PowerSeries Φ.R), Rep Φ β ζ Z D → Rep Φ β ζ (tr b hb Z) (fun i => sb b (D i))
def SRepFrob : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j) (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ (Z : Sy Ω l) (D : Fin β.d → PowerSeries Φ.R) (a : c.O), Rep Φ β ζ Z D → (∀ m, ∀ s ∈ Hm l A m, Z m (Φ.fr * s * Φ.fr⁻¹) 1 = (a : PadicAlgCl l) * Z m s 1) → ∀ i, Φ.tw 1 (D i) = Φ.act (β.mat a) D i
def SLangR : Prop :=
  ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ → (∀ x : R, x ∉ Ideal.span {(p : R)} → IsUnit x) → (∀ P : Polynomial R, P.Monic → 0 < P.natDegree → ∃ x : R, P.eval x ∈ Ideal.span {(p : R)}) → ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) R), IsUnit N.det → ∃ V : Matrix (Fin d) (Fin d) R, IsUnit V.det ∧ V.map σ = N * V
def SPeriod : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j), ∀ (c : Coef l) (β : Bas c) (a : c.O), IsUnit a → ∃ v : ℂ_[l], ‖v‖ = 1 ∧ ∀ x : Fin β.d → Φ.R, (∀ i, Φ.σ.symm (x i) = ∑ k, algebraMap ℤ_[l] Φ.R (β.mat a i k) * x k) → ∃ o : c.O, Φ.lam β x = v * algebraMap (PadicAlgCl l) ℂ_[l] (o : PadicAlgCl l)
def SContOf : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ Z : Sy Ω l, IwI c A Z → HasPres β A ζ Z → Cont A Z
def SKumEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ Z : Sy Ω l, IwI c A Z → Cont A Z → ∀ (b : ℕ) (hb : ¬ l ∣ b), HasPres β A ζ (sharp b hb Z)
def SIwOps : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (Z : Sy Ω l), IwI c A Z → ∀ (b : ℕ) (hb : ¬ l ∣ b), IwI c A (tr b hb Z) ∧ IwI c A (sharp b hb Z)
def SCob : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (Z : Sy Ω l), IwI c A Z → ∀ (φ : DirichletCharacter (Qbar l) l) (k : ℕ), 1 ≤ k → SpZero A φ k Z → ∃ (c₂ : ℕ) (w : Qbar l), w ∈ c.O ∧ ∀ s ∈ Ine (F := ℚ) A, ∀ n : ℕ, ∃ r₀, ∀ r, r₀ ≤ r → Cg n ((l : Qbar l) ^ c₂ * sp (eta φ k r) (Z r) s) ((eta φ k r (cycMod ℚ Ω l r s) - 1) * w)
def SDivAlg : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (g : ℕ) (hg : ¬ l ∣ g), 2 ≤ g → (∀ (r : ℕ) (x : (ZMod (l ^ r))ˣ), x ∈ Subgroup.zpowers (un g hg r)) → ∀ (φ : DirichletCharacter (Qbar l) l) (k : ℕ), 1 ≤ k → (∀ r : ℕ, ∃ c₃ : ℕ, ∀ (q : (ZMod (l ^ r))ˣ → Qbar l) (n : ℕ), (∀ x, Cg (n + c₃) (q (x * un g hg r) - φ (g : ZMod l) * (g : Qbar l) ^ k * q x) 0) → ∀ x, Cg n (q x) 0) ∧ ∀ μ : ∀ r : ℕ, (ZMod (l ^ r))ˣ → Qbar l, (∀ r x, μ r x ∈ c.O) → (∀ r (x : (ZMod (l ^ r))ˣ), μ r x = ∑ x' ∈ (Finset.univ.filter fun x' : (ZMod (l ^ (r + 1)))ˣ => red l r x' = x), μ (r + 1) x') → (∀ n : ℕ, ∃ r₀, ∀ r, r₀ ≤ r → Cg n (∑ x, eta φ k r x * μ r x) 0) → ∀ r, ∃ q : (ZMod (l ^ r))ˣ → Qbar l, (∀ x, q x ∈ c.O) ∧ ∀ x, μ r x = q (x * un g hg r) - φ (g : ZMod l) * (g : Qbar l) ^ k * q x
def SDiv : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (Z : Sy Ω l), IwI c A Z → Cont A Z → ∀ (φ : DirichletCharacter (Qbar l) l) (k : ℕ), 1 ≤ k → SpZero A φ k Z → ∃ (g : ℕ) (hg : ¬ l ∣ g) (c₂ : ℕ) (Z' : Sy Ω l), IwI c A Z' ∧ Cont A Z' ∧ ∀ m, ∀ s ∈ Hm l A m, ∀ x, (l : Qbar l) ^ c₂ * Z m s x = tr g hg Z' m s x - φ (g : ZMod l) * (g : Qbar l) ^ k * Z' m s x
def SEvHom : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j), ∀ m, 1 ≤ m → ∀ z : ℂ_[l], IsPrimitiveRoot z (l ^ m) → ∃ ε : lev Φ.R l m →+* ℂ_[l], (∀ y, ‖ε y‖ ≤ 1) ∧ (∀ x, ε (ev Φ.R l m (PowerSeries.C x)) = Φ.jh x) ∧ ε (ev Φ.R l m (1 + PowerSeries.X)) = z ∧ ∀ h : PowerSeries Φ.R, ‖ε (ev Φ.R l m h) - ∑ i ∈ Finset.range (l ^ (3 * m)), Φ.jh (h.coeff i) * (z - 1) ^ i‖ ≤ ‖(l : ℂ_[l]) ^ m‖
def SToBasis : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → ∀ (j : Ω →+* Qbar l), (∀ x ∈ A, ‖j x‖ ≤ 1) → ∀ (Z : Sy Ω l) (m n : ℕ) (ι : Type) [Fintype ι] (P : ι → Polynomial Ω) (o : ι → Qbar l), 1 ≤ m → (∀ i, ∀ x ∈ (P i).coeffs, x ∈ A ∧ ∀ s ∈ Ine (F := ℚ) A, s x = x) → (∀ i, o i ∈ c.O) → KumPres A n m (ζ n) (Z m) (fun i => (P i).eval (ζ m)) o → ∃ P' : Fin β.d → Polynomial (R0 A), BPres β A ζ Z m n P' ∧ ∀ b : (ZMod (l ^ m))ˣ, Cg n (htv j (ζ m) P o (b : ZMod (l ^ m)).val) (htv j (ζ m) (fun i => (P' i).map (R0 A).subtype) β.val (b : ZMod (l ^ m)).val)
def SClause1 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j) (c : Coef l) (β : Bas c) (ζ : ℕ → Ω), Roots l ζ → (∀ x ∈ A, ‖j x‖ ≤ 1) → ∀ Z : Sy Ω l, IwI c A Z → ∀ (d₀ : ℕ) (hd : ¬ l ∣ d₀) (D : Fin β.d → PowerSeries Φ.R) (a : c.O) (Gs : PowerSeries (Qbar l)) (v : ℂ_[l]) (vm : ℕ → Qbar l), Rep Φ β ζ (sharp d₀ hd Z) D → (∀ i, Φ.tw 1 (D i) = Φ.act (β.mat a) D i) → (∀ n, ‖Gs.coeff n‖ ≤ 1) → (∀ n, Φ.lam β (fun i => (D i).coeff n) = v * algebraMap (PadicAlgCl l) ℂ_[l] (Gs.coeff n)) → (∀ m, ‖algebraMap (PadicAlgCl l) ℂ_[l] (vm m) - v‖ ≤ ‖(l : ℂ_[l]) ^ m‖) → ∀ e₀ : ℕ, ∃ c₁ m₁ : ℕ, ∀ m, m₁ ≤ m → ∀ P : Fin β.d → Polynomial (R0 A), BPres β A ζ Z m (m - e₀) P → ∀ b : (ZMod (l ^ m))ˣ, Cg (m - c₁) (htv j (ζ m) (fun i => (P i).map (R0 A).subtype) β.val (b : ZMod (l ^ m)).val - (d₀ : Qbar l) * htv j (ζ m) (fun i => (P i).map (R0 A).subtype) β.val ((b * un d₀ hd m : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)).val) (vm m * (a : PadicAlgCl l) ^ m * tval Gs (l ^ (3 * m)) (j (ζ m) ^ (b : ZMod (l ^ m)).val))
def SIntShift : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (H : PowerSeries (Qbar l)), (∀ n, ‖H.coeff n‖ ≤ 1) → ∀ (g : ℕ), ¬ l ∣ g → ∀ (φ : DirichletCharacter (Qbar l) l) (k r : ℕ) (ξ : Qbar l), 1 ≤ r → IsPrimitiveRoot ξ (l ^ r) → Cg (2 * r) (intg φ k (sb g H) r ξ) (φ (g : ZMod l) * (g : Qbar l) ^ k * intg φ k H r ξ)
def SClause2 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (j : Ω →+* Qbar l) (Φ : Fr l A j), (∀ x ∈ A, ‖j x‖ ≤ 1) → ∀ (c : Coef l) (β : Bas c) (D D' : Fin β.d → PowerSeries Φ.R) (Gs : PowerSeries (Qbar l)) (v : ℂ_[l]) (g c₂ k : ℕ) (φ : DirichletCharacter (Qbar l) l) (θ : c.O), ¬ l ∣ g → (θ : PadicAlgCl l) = φ (g : ZMod l) * (g : Qbar l) ^ k → ‖v‖ = 1 → (∀ n, ‖Gs.coeff n‖ ≤ 1) → (∀ n, Φ.lam β (fun i => (D i).coeff n) = v * algebraMap (PadicAlgCl l) ℂ_[l] (Gs.coeff n)) → (∀ i, Φ.act (β.mat ((l : c.O) ^ c₂)) D i = sb g (D' i) - Φ.act (β.mat θ) D' i) → IntZero φ k Gs
def SCore : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ (c : Coef l) (Z : Sy Ω l) (a : Qbar l) (j : Ω →+* Qbar l) (d₀ e₀ m₀ : ℕ) (ζ : ℕ → Ω), IwI c A Z → ‖a‖ = 1 → (∀ σ ∈ Dec (F := ℚ) A, IsFrob A l σ → cycBar ℚ Ω l σ = 1 → ∀ m, ∀ s ∈ Hm l A m, Z m (σ * s * σ⁻¹) 1 = a * Z m s 1) → (∀ x ∈ A, ‖j x‖ ≤ 1) → ¬ l ∣ d₀ → Roots l ζ → (∀ m, m₀ ≤ m → ∃ (ι : Type) (_ : Fintype ι) (P : ι → Polynomial Ω) (o : ι → Qbar l), (∀ i, ∀ x ∈ (P i).coeffs, x ∈ A ∧ ∀ s ∈ Ine (F := ℚ) A, s x = x) ∧ (∀ i, o i ∈ c.O) ∧ KumPres A (m - e₀) m (ζ (m - e₀)) (Z m) (fun i => (P i).eval (ζ m)) o) → ∃ (Gs : PowerSeries (Qbar l)) (v : ℕ → Qbar l) (c₁ m₁ : ℕ), (∀ n, Gs.coeff n ∈ c.O) ∧ (∀ m, ‖v m‖ = 1 ∧ Cg m (v (m + 1)) (v m)) ∧ (∀ m, m₁ ≤ m → ∀ (ι : Type) (_ : Fintype ι) (P : ι → Polynomial Ω) (o : ι → Qbar l), (∀ i, ∀ x ∈ (P i).coeffs, x ∈ A ∧ ∀ s ∈ Ine (F := ℚ) A, s x = x) → (∀ i, o i ∈ c.O) → KumPres A (m - e₀) m (ζ (m - e₀)) (Z m) (fun i => (P i).eval (ζ m)) o → ∀ ψ : DirichletCharacter (Qbar l) (l ^ m), Cg (m - c₁) ((1 - (d₀ : Qbar l) * ψ⁻¹ (d₀ : ZMod (l ^ m))) * ∑ b : (ZMod (l ^ m))ˣ, ψ b * htv j (ζ m) P o (b : ZMod (l ^ m)).val) (v m * a ^ m * ∑ b : (ZMod (l ^ m))ˣ, ψ b * tval Gs (l ^ (3 * m)) (j (ζ m) ^ (b : ZMod (l ^ m)).val))) ∧ ∀ (φ : DirichletCharacter (Qbar l) l) (k : ℕ), 1 ≤ k → SpZero A φ k Z → IntZero φ k Gs
end UpperTheory.Kd.C7


