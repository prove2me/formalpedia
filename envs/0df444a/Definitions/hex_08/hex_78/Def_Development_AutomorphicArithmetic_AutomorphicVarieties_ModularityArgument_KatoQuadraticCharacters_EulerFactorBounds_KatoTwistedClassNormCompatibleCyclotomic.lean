-- Prove2me | Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T17:40:59.299801+00:00
-- url     : https://prove2.me/theorems/0878e8dd-84a8-5b24-ad37-e71d87afbd83
-- title:
--   Kato Twisted Class Norm Compatible Cyclotomic
-- statement:
--   Definitions and structural lemmas for Kato Twisted Class Norm Compatible Cyclotomic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/KatoTwistedClassNormCompatibleCyclotomic.lean

import Definitions.hex_7f.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_LiftsWith
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7c.hex_a2.Thm_Formalism_FG_FormalGroupCoefficients_lin
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_41.hex_9e.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_lin
import Theorems.hex_b4.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lin
import Theorems.hex_14.hex_50.Thm_Formalism_FourierDecayAlt_P_MAx1_inv1
import Theorems.hex_6e.hex_17.Thm_Formalism_FourierDecayAlt_P_Mx2_inv1
import Theorems.hex_82.hex_9d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lin
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_5c.hex_51.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_adjugate
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_e8.hex_50.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_dn
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_25.hex_35.Thm_Formalism_L2_Forms_Forms0_up
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_ad.hex_3a.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_eq
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_GLm_Cell_Ov_tt
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_9b.hex_5e.Thm_GlobalTheory_NormSum_Denom_InCodiff_gal
import Theorems.hex_fd.hex_8f.Thm_GlobalTheory_RayZeta_IsRayValue_eq
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_12.hex_6b.Thm_GlobalTheory_TorsionGenerators_IsGenSystem_up
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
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
open scoped MatrixGroups Matrix Classical
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4
namespace UpperTheory.V.Z.Kato.Nb
section
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
structure Lev (l n N M₀ M : ℕ) (g : SL(2, ℤ)) : Prop where
  eq : M = N * M₀
  dN : N ∣ M₀
  dl : l ^ n ∣ M₀
  pos : 1 ≤ n
  cop : Nat.Coprime l N
  g0 : (N : ℤ) ∣ en g 1 0
def Bas (l N : ℕ) {M : ℕ} (x y : Row M) : Prop :=
  Nat.Coprime l N ∧ ((x 0).val : ZMod l) * ((y 1).val : ZMod l) - ((x 1).val : ZMod l) * ((y 0).val : ZMod l) ≠ 0
def tp (p M : ℕ) (t : Fin 2 → ZMod p) : Row (p * M) := fun i => ((M * (t i).val : ℕ) : ZMod (p * M))
def pushB (X : Tower Ω ε) (p M : ℕ) [Fact p.Prime] (a : Fam X (p * M)) : Fam X M := fun x y =>
  ∏ tt ∈ Finset.univ.filter (fun tt : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => tt.1 0 * tt.2 1 - tt.1 1 * tt.2 0 ≠ 0),
    a (up p M x + tp p M tt.1) (up p M y + tp p M tt.2)
def lin (p N : ℕ) : Option (Fin p) → Fin 2 → ZMod p
  | none => ![0, 1]
  | some j => ![1, ((N * (j : ℕ) : ℕ) : ZMod p)]
def pushL (X : Tower Ω ε) (p N M : ℕ) [Fact p.Prime] (a : Fam X (p * M)) : Fam X M := fun x y =>
  ∏ o : Option (Fin p), ∏ i : ZMod p, ∏ j : ZMod p, a (up p M x + tp p M (i • lin p N o)) (up p M y + tp p M (j • lin p N o))
def hP (l p N : ℕ) : Option (Fin p) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![en (sgD N l p) 0 0 * p, N * en (sgD N l p) 0 1; en (sgD N l p) 1 0 / N * p, en (sgD N l p) 1 1]
  | some j => !![1, N * ((j : ℕ) : ℤ); 0, p]
def heF (X : Tower Ω ε) (l p N M : ℕ) (a : Fam X M) : Fam X M := fun x y =>
  ∏ o : Option (Fin p), slU X (toGQ (hP l p N o))
    (a (x ᵥ* (hP l p N o).adjugate.map (Int.castRingHom (ZMod M))) (y ᵥ* (hP l p N o).adjugate.map (Int.castRingHom (ZMod M))))
end
instance primeNeZero (p : ℕ) [h : Fact p.Prime] : NeZero p := ⟨h.out.ne_zero⟩
def SApi : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n : ℕ), Equivalence (CgF X l n) ∧ (∀ a b a' b', CgF X l n a b → CgF X l n a' b' → CgF X l n (a + a') (b + b') ∧ CgF X l n (a - a') (b - b')) ∧
    (∀ (k : ℤ_[l]) a b, CgF X l n a b → CgF X l n (k • a) (k • b)) ∧
    (∀ (ι : Type) (S : Finset ι) (a b : ι → X.Fn l), (∀ i ∈ S, CgF X l n (a i) (b i)) → CgF X l n (∑ i ∈ S, a i) (∑ i ∈ S, b i)) ∧
    (∀ (k k' : ℤ_[l]) (a : X.Khat l), (l : ℤ_[l]) ^ n ∣ k - k' → AdicCompletion.eval (idl l) (X.Kl l) n (k • a - k' • a) = 0) ∧
    (∀ m a b, CgF X l n a b → CgF X l n (X.act l m a) (X.act l m b)) ∧
    (∀ s a b, CgF X l n a b → CgF X l n (X.galB l s a) (X.galB l s b)) ∧
    (∀ a b, CgF X l (n + 1) a b → CgF X l n a b) ∧ (∀ a b, CgF X l 0 a b) ∧
    (∀ s t a, X.galB l (s * t) a = X.galB l s (X.galB l t a)) ∧ ∀ a, X.galB l 1 a = a
def SCls : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n : ℕ), (∀ f : X.Kˣ, Rep X l n f (clsK X l n (f : X.K))) ∧
    (∀ f f' a a', Rep X l n f a → Rep X l n f' a' → Rep X l n (f * f') (a + a') ∧ Rep X l n (f / f') (a - a')) ∧
    (∀ f a (k : ℕ), Rep X l n f a → Rep X l n (f ^ k) ((k : ℤ_[l]) • a)) ∧
    (∀ f f' a a', Rep X l n f a → Rep X l n f' a' → Cgr (l ^ n) f f' → AdicCompletion.eval (idl l) (X.Kl l) n (a - a') = 0) ∧
    (∀ (φ : X.K ≃+* X.K) f a, Rep X l n f a → Rep X l n (Units.map (φ : X.K →* X.K) f) (X.kmap l φ a)) ∧
    (∀ f a, Rep X l (n + 1) f a → Rep X l n f a) ∧
    ∀ (f : X.Kˣ) (k : ℤ_[l]) a, Rep X l n f a → ∃ j : ℕ, Rep X l n (f ^ j) (k • a)
def SInvApi : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w n : ℕ), InvM X l N w n 0 ∧ (∀ a b, InvM X l N w n a → InvM X l N w n b → InvM X l N w n (a + b) ∧ InvM X l N w n (a - b)) ∧
    (∀ (k : ℤ_[l]) a, InvM X l N w n a → InvM X l N w n (k • a)) ∧ (∀ a b, CgF X l n a b → InvM X l N w n b → InvM X l N w n a) ∧
    (∀ (ι : Type) (S : Finset ι) (a : ι → X.Fn l), (∀ i ∈ S, InvM X l N w n (a i)) → InvM X l N w n (∑ i ∈ S, a i)) ∧
    (∀ a, InvM X l N w (n + 1) a → InvM X l N w n a) ∧ (∀ a, InvM X l N w 0 a) ∧
    ∀ (m : (Matrix (Fin 2) (Fin 2) ℤ)) t, 0 < m.det → PolMod X l w n t → PolMod X l w n (X.act l m t)
def SGalAct : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w n : ℕ), 0 < N → ∀ (s : Ω ≃ₐ[ℚ] Ω) a, InvM X l N w n a → InvM X l N w n (X.galB l s a) ∧
    ∀ δ ∈ CongruenceSubgroup.Gamma0 N ⊓ CongruenceSubgroup.Gamma0 l,
      InvM X l N w n (X.act l (δ : (Matrix (Fin 2) (Fin 2) ℤ)) a) ∧ CgF X l n (X.galB l s (X.act l (δ : (Matrix (Fin 2) (Fin 2) ℤ)) a)) (X.act l (δ : (Matrix (Fin 2) (Fin 2) ℤ)) (X.galB l s a))
def SHeckeInv : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w n p : ℕ), 0 < N → p.Prime → Nat.Coprime p (l * N) → ∀ a, InvM X l N w n a → InvM X l N w n (X.heckeT N l p a)
def SHeckeGal : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w n p : ℕ), 0 < N → p.Prime → Nat.Coprime p (l * N) → ∀ (s : Ω ≃ₐ[ℚ] Ω) a, InvM X l N w n a →
    CgF X l n (X.galB l s (X.heckeT N l p a)) (X.heckeT N l p (X.galB l s a))
def SCdFacts : Prop :=
  ∀ (N M₀ M : ℕ) [NeZero N] [NeZero M₀] [NeZero M], M = N * M₀ →
    (∀ m m' : Matrix (Fin 2) (Fin 2) (ZMod M), ((m 1 0).val : ZMod N) = 0 → ((m' 1 0).val : ZMod N) = 0 →
      cD N M₀ (m * m') = cD N M₀ m * cD N M₀ m') ∧ cD N M₀ (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = 1 ∧
    (∀ m : GL (Fin 2) (ZMod M), (((m : Matrix (Fin 2) (Fin 2) (ZMod M)) 1 0).val : ZMod N) = 0 → ∀ x y : Row M₀, Ok x y →
      Ok (x ᵥ* cD N M₀ (m : Matrix (Fin 2) (Fin 2) (ZMod M))) (y ᵥ* cD N M₀ (m : Matrix (Fin 2) (Fin 2) (ZMod M)))) ∧
    ∀ h h' : (Matrix (Fin 2) (Fin 2) ℤ), !![(N : ℤ), 0; 0, 1] * h = h' * !![(N : ℤ), 0; 0, 1] →
      cD N M₀ (h.map (Int.castRingHom (ZMod M))) = h'.map (Int.castRingHom (ZMod M₀))
def SSlD : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (N : ℕ), 0 < N →
    (∀ s f, X.gal s (slD X N f) = slD X N (X.gal s f)) ∧
    (∀ h h' : (Matrix (Fin 2) (Fin 2) ℤ), 0 < h.det → !![(N : ℤ), 0; 0, 1] * h = h' * !![(N : ℤ), 0; 0, 1] → ∀ f,
      X.sl (toGQ h) (slD X N f) = slD X N (X.sl (toGQ h') f)) ∧
    (∀ γ : SL(2, ℤ), toGQ (γ : (Matrix (Fin 2) (Fin 2) ℤ)) = ofSL γ) ∧
    (∀ h h' : (Matrix (Fin 2) (Fin 2) ℤ), 0 < h.det → 0 < h'.det → toGQ (h * h') = toGQ h * toGQ h') ∧
    (∀ m (q : GQ), ∀ f ∈ X.Un m, slU X q f ∈ X.Un m) ∧ (∀ m s, ∀ f ∈ X.Un m, galU X s f ∈ X.Un m) ∧
    (∀ m, 1 ∈ X.Un m ∧ ∀ f ∈ X.Un m, ∀ f' ∈ X.Un m, f * f' ∈ X.Un m ∧ f⁻¹ ∈ X.Un m) ∧
    ∀ (M : ℕ) [NeZero M] (s : Ω ≃ₐ[ℚ] Ω), cyc M s = (cycM M s : ZMod M) ∧ (∀ t : Ω ≃ₐ[ℚ] Ω, cycM M (s * t) = cycM M s * cycM M t) ∧
      (∀ y, cycM M (repM M y : Ω ≃ₐ[ℚ] Ω) = y) ∧ (s ∈ fixMu Ω M ↔ cycM M s = 1) ∧
      ∀ (M' : ℕ) [NeZero M'] (h : M' ∣ M), Units.map (ZMod.castHom h (ZMod M')).toMonoidHom (cycM M s) = cycM M' s
def SCycZ : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (r : ℕ) (s : Ω ≃ₐ[ℚ] Ω),
    cycMod (F := ℚ) (Ω := Ω) l r s = cycM (l ^ r) s ∧
      (l : ℤ_[l]) ^ r ∣ (cyclotomicCharacter Ω l s.toRingEquiv : ℤ_[l]) - ((cycM (l ^ r) s : ZMod (l ^ r)).val : ℤ_[l])
def SXiMul : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → ∀ (x y : Row M₀), Ok x y → ∀ (P : (ZMod M)ˣ → Prop),
    (∀ a a' b b' : Fam X M₀, (∀ x y, Ok x y → Cgr (l ^ n) (a x y) (a' x y * b x y / b' x y)) →
      CgF X l n (Xi X l n N M₀ M w g x y P a)
        (Xi X l n N M₀ M w g x y P a' + (Xi X l n N M₀ M w g x y P b - Xi X l n N M₀ M w g x y P b'))) ∧
    (∀ (a : Fam X M₀) (k : ℕ), CgF X l n (Xi X l n N M₀ M w g x y P fun x y => a x y ^ k) ((k : ℤ_[l]) • Xi X l n N M₀ M w g x y P a)) ∧
    (∀ a : Fam X M₀, CgF X l n (Xi X l (n + 1) N M₀ M w g x y P a) (Xi X l n N M₀ M w g x y P a)) ∧
    ∀ (a : Fam X M₀) (A : Type) (π : (ZMod M)ˣ → A) (t : A) [DecidableEq A],
      Xi X l n N M₀ M w g x y (fun z => π z = t) a =
        ∑ z ∈ Finset.univ.filter (fun z => π z = t), Xi X l n N M₀ M w g x y (fun z' => z' = z) a
def SXiTw : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → ∀ (x y : Row M₀) (P : (ZMod M)ˣ → Prop) (a : Fam X M₀) (s : Ω ≃ₐ[ℚ] Ω),
    CgF X l n (Xi X l n N M₀ M w g x y P (tw X (l ^ n) M₀ s a)) (X.galB l s (Xi X l n N M₀ M w g x y (fun z => P (z * cycM M s)) a))
def SXiAct : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → ∀ (x y : Row M₀), Ok x y → ∀ (P : (ZMod M)ˣ → Prop) (a : Fam X M₀), Eqv X (l ^ n) M₀ a →
    ∀ δ ∈ CongruenceSubgroup.Gamma0 N ⊓ CongruenceSubgroup.Gamma0 l, ∀ ν : (ZMod M)ˣ,
      ((ν : ZMod M).val : ZMod N) = (en δ 0 0 : ZMod N) → ((ν : ZMod M).val : ZMod (l ^ n)) = 1 → (∀ z, P (z * ν ^ 2) ↔ P z) →
      CgF X l n (X.act l (δ : (Matrix (Fin 2) (Fin 2) ℤ)) (Xi X l n N M₀ M w g x y P a))
        (Xi X l n N M₀ M w g (((ν : ZMod M).val : ZMod M₀) • x) (((ν : ZMod M).val : ZMod M₀) • y) P a)
def SXiInv : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → LiftsWith X l N w (cL X l N w) →  ∀ (x y : Row M₀), Ok x y → ∀ (P : (ZMod M)ˣ → Prop) (a : Fam X M₀), Eqv X (l ^ n) M₀ a →
    InvM X l N w n (Xi X l n N M₀ M w g x y P a)
def SXiScal : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → ∀ (x y : Row M₀) (P : (ZMod M)ˣ → Prop) (a : Fam X M₀) (ν : (ZMod M)ˣ), ((ν : ZMod M).val : ZMod N) = 1 →
    CgF X l n (((ν : ZMod M).val : ℤ_[l]) ^ w • Xi X l n N M₀ M w g (((ν : ZMod M).val : ZMod M₀) • x) (((ν : ZMod M).val : ZMod M₀) • y) P a)
      (((ν : ZMod M).val : ℤ_[l]) ^ 2 • Xi X l n N M₀ M w g x y (fun z => P (z * ν⁻¹ ^ 2)) a)
def SXiCoh : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → LiftsWith X l N w (cL X l N w) →  ∀ (x y : Row M₀), Ok x y → ∀ (A : Type) [Group A] (π : (ZMod M)ˣ →* A) (u u' : (Ω ≃ₐ[ℚ] Ω) → Fam X M₀),
    Coh X (l ^ n) M₀ u u' → CohB X l N w n (fun s => (π (cycM M s))⁻¹)
      (fun s t => Xi X l n N M₀ M w g x y (fun z => π z = t) (u s)) fun s t => Xi X l n N M₀ M w g x y (fun z => π z = t) (u' s)
def SXiOne : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → ∀ (x y : Row M₀), Ok x y → ∀ (a : Fam X M₀), Eqv X (l ^ n) M₀ a →
    CgF X l n (trM X l N M w g (clsK X l n (slD X N (a x y : X.K)))) (Xi X l n N M₀ M w g x y (fun z => z = 1) a)
def STrM : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → LiftsWith X l N w (cL X l N w) →  ∀ a : X.Kˣ, a ∈ X.Un (l ^ n) → InvMod X M (l ^ n) a → InvM X l N w n (trM X l N M w g (clsK X l n (a : X.K))) ∧
    ∀ σ ∈ fixMu Ω M, CgF X l n (X.galB l σ (trM X l N M w g (clsK X l n (a : X.K)))) (trM X l N M w g (clsK X l n (X.gal σ a)))
def STopRel : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → LiftsWith X l N w (cL X l N w) →  ∀ (c d : ℕ) ws, Laws X l c d ws → Lv c d M₀ → ∀ (x y : Row M₀), Ok x y → ∀ x' y' : Fin 2 → ℚ,
    (∀ i, ∃ j : ℤ, x' i = toQ M₀ x i + j) → (∀ i, ∃ j : ℤ, y' i = toQ M₀ y i + j) →
    ∃ β, InvM X l N w n β ∧ ∀ σ ∈ fixMu Ω M, CgF X l n (clsG X l n N M w c d g x' y' σ)
      (Xi X l n N M₀ M w g x y (fun z => z = 1) (ws n M₀ σ) + (X.galB l σ β - β))
def STopCocG : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → LiftsWith X l N w (cL X l N w) →  ∀ (x y : Row M₀), Ok x y → ∀ u, IsCoc X (l ^ n) M₀ u → ∀ z β, InvM X l N w n β →
    (∀ σ ∈ fixMu Ω M, CgF X l n (z σ) (Xi X l n N M₀ M w g x y (fun z => z = 1) (u σ) + (X.galB l σ β - β))) → TopCoc X l N w n M z
def SBridge : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → LiftsWith X l N w (cL X l N w) →  ∀ (x y : Row M₀), Ok x y → ∀ u, IsCoc X (l ^ n) M₀ u → ∀ z β, InvM X l N w n β →
    (∀ σ ∈ fixMu Ω M, CgF X l n (z σ) (Xi X l n N M₀ M w g x y (fun z => z = 1) (u σ) + (X.galB l σ β - β))) →
    ∀ (A : Type) [Group A] [DecidableEq A] (π : (ZMod M)ˣ →* A), CohB X l N w n (fun s => (π (cycM M s))⁻¹)
      (GlobalTheory.KA.push π (shB X l M z)) fun s t => Xi X l n N M₀ M w g x y (fun z => π z = t) (u s)
def SCohApi : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w n : ℕ), 0 < N → ∀ (A : Type) [CommGroup A] (κ : (Ω ≃ₐ[ℚ] Ω) → A), Equivalence (CohB X l N w n κ) ∧
    (∀ z z', (∀ s y, CgF X l n (z s y) (z' s y)) → CohB X l N w n κ z z') ∧
    (∀ z z' v v', CohB X l N w n κ z z' → CohB X l N w n κ v v' → CohB X l N w n κ (z + v) (z' + v') ∧ CohB X l N w n κ (z - v) (z' - v')) ∧
    (∀ (k : ℤ_[l]) (t : A) z z', CohB X l N w n κ z z' → CohB X l N w n κ (fun s y => k • z s (y * t)) fun s y => k • z' s (y * t)) ∧
    (∀ z z', CohB X l N w (n + 1) κ z z' → CohB X l N w n κ z z') ∧ (∀ z z', CohB X l N w 0 κ z z') ∧
    (∀ (A' : Type) [CommGroup A'] [Fintype A] [DecidableEq A'] (π : A →* A') z z', CohB X l N w n κ z z' →
      CohB X l N w n (fun s => π (κ s)) (GlobalTheory.KA.push π z) (GlobalTheory.KA.push π z')) ∧
    ∀ p : ℕ, p.Prime → Nat.Coprime p (l * N) → ∀ z z', CohB X l N w n κ z z' →
      CohB X l N w n κ (fun s y => X.heckeT N l p (z s y)) (fun s y => X.heckeT N l p (z' s y)) ∧
      CohB X l N w n κ (fun s y => X.diam N l p (z s y)) fun s y => X.diam N l p (z' s y)
def SXiDist : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → ∀ (M' : ℕ) [NeZero M'] [NeZero (l * M₀)] (h : M ∣ M'), M' = N * (l * M₀) → ∀ x y : Row (l * M₀), Bas l N x y →
    ∀ (P : (ZMod M)ˣ → Prop) (a : Fam X (l * M₀)),
      CgF X l n (Xi X l n N (l * M₀) M' w g x y (fun z => P (Units.map (ZMod.castHom h (ZMod M)).toMonoidHom z)) a)
        (Xi X l n N M₀ M w g (dn l M₀ x) (dn l M₀ y) P (pushD X l M₀ a))
def SXiTame : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → ∀ (p M' : ℕ) [Fact p.Prime] [NeZero M'] [NeZero (p * M₀)] (h : M ∣ M'), M' = N * (p * M₀) → Nat.Coprime p M →
    ∀ (x y : Row M₀) (t t' : Fin 2 → ZMod p), t 0 * t' 1 - t 1 * t' 0 ≠ 0 → ∀ (P : (ZMod M)ˣ → Prop) (a : Fam X (p * M₀)),
      CgF X l n (Xi X l n N (p * M₀) M' w g (up p M₀ x + tp p M₀ t) (up p M₀ y + tp p M₀ t')
          (fun z => P (Units.map (ZMod.castHom h (ZMod M)).toMonoidHom z)) a)
        (Xi X l n N M₀ M w g x y P (pushB X p M₀ a))
def SPairs : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (p N M₀ : ℕ) [Fact p.Prime] [NeZero M₀], Nat.Coprime p (N * M₀) →
    ∀ (a : Fam X (p * M₀)) (x y : Row M₀), pushB X p M₀ a x y * pushL X p N M₀ a x y =
      pushD X p M₀ a ((p : ZMod M₀) • x) ((p : ZMod M₀) • y) * a (up p M₀ x) (up p M₀ y) ^ p
def SLineCoh : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ p c d : ℕ) [Fact p.Prime] [NeZero N] [NeZero M₀], Nat.Coprime p (l * N * M₀) → ∀ ws, Laws X l c d ws → Lv c d (p * M₀) →
    Coh X (l ^ n) M₀ (fun s => pushL X p N M₀ (ws n (p * M₀) s)) fun s => heF X l p N M₀ (ws n M₀ s)
def SXiHecke : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n N M₀ M w : ℕ) [NeZero N] [NeZero M₀] [NeZero M] (g : SL(2, ℤ)), Lev l n N M₀ M g → ∀ (p : ℕ) [Fact p.Prime] (q : (ZMod M)ˣ), (q : ZMod M) = p → ∀ (x y : Row M₀) (P : (ZMod M)ˣ → Prop) (a : Fam X M₀),
    CgF X l n (X.heckeT N l p (Xi X l n N M₀ M w g ((p : ZMod M₀) • x) ((p : ZMod M₀) • y) (fun z => P (z * q)) a))
      ((p : ℤ_[l]) • Xi X l n N M₀ M w g x y P (heF X l p N M₀ a))
def STop0 : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N : ℕ) [NeZero N] (x : ZMod N) (c d w : ℕ) (g : SL(2, ℤ)), Hyp l N c d g → (∃ ws, Laws X l c d ws) → LiftsWith X l N w (cL X l N w) →  ∀ n r : ℕ, TopCoc X l N w n (topM l n r (N * N)) (cls0 X l n r N x c d w g)
def STopT : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N p : ℕ) [NeZero N] [NeZero p] (x : ZMod N) (c d w : ℕ) (g : SL(2, ℤ)), Hyp l N c d g → p.Prime → Nat.Coprime p (l * N * c * d) → (∃ ws, Laws X l c d ws) → LiftsWith X l N w (cL X l N w) →  ∀ n r : ℕ, TopCoc X l N w n (lvT l n r N p) (clsT X l n r N p x c d w g)
def KatoClassNormCompatibleCyclotomic : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N : ℕ) [NeZero N] (x : ZMod N) (c d w : ℕ) (g : SL(2, ℤ)), Hyp l N c d g → (∃ ws, Laws X l c d ws) → LiftsWith X l N w (cL X l N w) →  ∀ n r : ℕ, CohB X l N w n (fun s => (cycMod (F := ℚ) (Ω := Ω) l r s)⁻¹) (GlobalTheory.KA.push (redL l r) (Y0 X l n (r + 1) N x c d w g)) (Y0 X l n r N x c d w g)
def KatoClassCompatibleModPowers : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N : ℕ) [NeZero N] (x : ZMod N) (c d w : ℕ) (g : SL(2, ℤ)), Hyp l N c d g → (∃ ws, Laws X l c d ws) → LiftsWith X l N w (cL X l N w) →  ∀ n r : ℕ, CohB X l N w n (fun s => (cycMod (F := ℚ) (Ω := Ω) l r s)⁻¹) (Y0 X l (n + 1) r N x c d w g) (Y0 X l n r N x c d w g)
def KatoTwistedClassNormCompatibleCyclotomic : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N p : ℕ) [NeZero N] [NeZero p] (x : ZMod N) (c d w : ℕ) (g : SL(2, ℤ)), Hyp l N c d g → p.Prime → Nat.Coprime p (l * N * c * d) → (∃ ws, Laws X l c d ws) → LiftsWith X l N w (cL X l N w) →  ∀ n r : ℕ, CohB X l N w n (kT l r p)
    (GlobalTheory.KA.push (Prod.map id (redL l r)) (YT X l n (r + 1) N p x c d w g)) (YT X l n r N p x c d w g)
def KatoTwistedClassCompatibleModPowers : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N p : ℕ) [NeZero N] [NeZero p] (x : ZMod N) (c d w : ℕ) (g : SL(2, ℤ)), Hyp l N c d g → p.Prime → Nat.Coprime p (l * N * c * d) → (∃ ws, Laws X l c d ws) → LiftsWith X l N w (cL X l N w) →  ∀ n r : ℕ, CohB X l N w n (kT l r p) (YT X l (n + 1) r N p x c d w g) (YT X l n r N p x c d w g)
def KatoClassHeckeEulerFactorRelation : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N p : ℕ) [NeZero N] [NeZero p] (x : ZMod N) (c d w : ℕ) (g : SL(2, ℤ)), Hyp l N c d g → p.Prime → Nat.Coprime p (l * N * c * d) → (∃ ws, Laws X l c d ws) → LiftsWith X l N w (cL X l N w) →  ∀ n r : ℕ, CohB X l N w n (fun s => (cycMod (F := ℚ) (Ω := Ω) l r s)⁻¹)
    (fun s y => (p : ℤ_[l]) • ∑ a, YT X l n r N p x c d w g s (a, y))
    fun s y => (p : ℤ_[l]) • Y0 X l n r N x c d w g s y - X.heckeT N l p (Y0 X l n r N x c d w g s (y * inv1 (l ^ r) p)) +
      (p : ℤ_[l]) ^ w • X.diam N l p (Y0 X l n r N x c d w g s (y * inv1 (l ^ r) p ^ 2))
def SBStab : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w : ℕ), 0 < N → ∀ b ∈ X.B N l w, (∀ s, X.galB l s b ∈ X.B N l w) ∧
    (∀ δ ∈ CongruenceSubgroup.Gamma0 N ⊓ CongruenceSubgroup.Gamma0 l, X.act l (δ : Matrix (Fin 2) (Fin 2) ℤ) b ∈ X.B N l w) ∧
    ∀ p : ℕ, p.Prime → Nat.Coprime p (l * N) → X.heckeT N l p b ∈ X.B N l w
def SLiftOk : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w : ℕ) [NeZero N],
    l ≠ 2 → Nat.Coprime l N → Odd w → LiftsWith X l N w (cL X l N w)
end UpperTheory.V.Z.Kato.Nb
end


