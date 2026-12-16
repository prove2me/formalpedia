-- Prove2me | Definitions.hex_3a.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryPrimeFunction
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryPrimeFunction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:36:49.311268+00:00
-- url     : https://prove2.me/theorems/3accee0d-9ba1-5062-bfb1-e9333e5a90e1
-- title:
--   Auxiliary Prime Function
-- statement:
--   Definitions and structural lemmas for Auxiliary Prime Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/AuxiliaryPrimeFunction.lean

import Mathlib
import Definitions.hex_9a.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
import Definitions.hex_26.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_ApartOfNotMem
import Definitions.hex_33.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PackExOf
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_b3.hex_7a.Thm_GlobalTheory_GalCut_InScope_all
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_c0.hex_f4.Thm_GlobalTheory_UT_PrimPull_CoefPull_off
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCx GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open UpperTheory.Gal.CertificateRingHomMap (GUf Plc comp cj)
open UpperTheory.Gal.LocalSmoothExtension UpperTheory.Gal.W2.Seed
open UpperTheory.Gal.Int.Geo (Integ IsFnL)
open Formalism.UG (Hecke conv)
open scoped TensorProduct Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.Spc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {A : Arith E} {n p : ℕ} [Fact p.Prime]
instance algAt (S : Setup A n p) (w : Plc E) : Algebra S.G.F (w.adicCompletion E) := inferInstanceAs (Algebra E (w.adicCompletion E))
def Spl (E : Type) [Field E] [NumberField E] [IsCMField E] (p : ℕ) : Type := {w : Plc E // IsSplitAt w ∧ (p : 𝓞 E) ∉ w.asIdeal}
abbrev fac {S : Setup A n p} (T : Tr S) (hc : LocComm) (w : Spl E p) : Loc S.G.GAf (GL (Fin n) (w.1.adicCompletion E)) :=
  T.at hc w.1 w.2.1 w.2.2
structure Half (q : ℕ) (W : Finset (Spl E p)) : Prop where
  above : ∀ w ∈ W, (q : 𝓞 E) ∈ w.1.asIdeal
  all : ∀ u : Plc E, (q : 𝓞 E) ∈ u.asIdeal → ∃ w ∈ W, w.1 = u ∨ cj w.1 = u
  apart : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → GlobalTheory.Cong.Apart w.1 w'.1
def InSc {k : Type} [Field k] {n : ℕ} (X : Set (GL (Fin n) k)) (x : GL (Fin n) k) : Prop :=
  ∃ (c : kˣ) (y : GL (Fin n) k), y ∈ X ∧ x = GeneralLinearGroup.scalar (Fin n) c * y
def PlEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p) (T : Tr S) (hc : LocComm)
    (w : Spl E p), ∃ P : Pl S.G (w.1.adicCompletion E), ∀ g, P.at g = ((fac T hc w).pr g : Matrix (Fin n) (Fin n) (w.1.adicCompletion E))
def SplitEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Lv : G.Level) (k : Type) [Field k] [TopologicalSpace k] [Algebra G.F k] (P : Pl G k)
    (L : Loc G.GAf (GL (Fin G.n) k)), (∀ g, P.at g = (L.pr g : Matrix (Fin G.n) (Fin G.n) k)) →
    ∀ Kw : Subgroup (GL (Fin G.n) k), IsOpen (Kw : Set (GL (Fin G.n) k)) → IsCompact (Kw : Set (GL (Fin G.n) k)) →
    L.Fact Lv.K.toSubgroup Kw → ∃ (_ : TopologicalSpace L.pr.ker) (_ : IsTopologicalGroup L.pr.ker) (_ : T2Space L.pr.ker)
      (S : Split P Lv.K.toSubgroup L.pr.ker), ∀ g h, S.e.symm (g, h) = L.loc g * h
def AdmCusp : Prop :=
  ∀ (X : Type) [Group X] (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    [MeasurableSpace k] [BorelSpace k] (n : ℕ) (Ty : TyLev X (GL (Fin n) k)),
    IsOpen (Ty.J : Set (GL (Fin n) k)) → IsCompact (Ty.J : Set (GL (Fin n) k)) → IsOpen (Ty.ψ.ker : Set Ty.J) →
    (∀ (σ : SmIrr (GL (Fin n) k)) (v : σ.V), v ≠ 0 → (∀ g : Ty.J, σ.ρ g v = ((Ty.ψ g : ℂˣ) : ℂ) • v) → GlobalTheory.SmGL.IsCuspidal σ.ρ) →
    ∀ f, Ty.admitted f → ∀ h : X, Ty.L.pr h = 1 → NoConst fun g => f (Ty.L.loc g * h)
def IwInv : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (t : GL (Fin n) k),
    ∃ φ ∈ Hecke ℂ (GlobalTheory.SmGL.iwahori k (Fin n)),
      conv (GlobalTheory.SmGL.iwahori k (Fin n)) φ (Formalism.UG.dosetInd ℂ (GlobalTheory.SmGL.iwahori k (Fin n)) t) =
        Formalism.UG.dosetInd ℂ (GlobalTheory.SmGL.iwahori k (Fin n)) 1
def RegOf : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p) (T : Tr S) (hc : LocComm)
    (q : ℕ), q.Prime → q ≠ p → ∀ W : Finset (Spl E p), Half q W → ∀ g : S.G.GAf,
    (∀ w ∈ W, ((fac T hc w).pr g : Matrix (Fin n) (Fin n) (w.1.adicCompletion E)).charpoly.Separable) → GlobalTheory.LKCx.RegAf S.G g
structure Data {S : Setup A n p} (T : Tr S) (hc : LocComm) (w₀ : Spl E p) (q : ℕ) (W : Finset (Spl E p))
    (Ty : TyLev S.G.GAf (GL (Fin n) (w₀.1.adicCompletion E))) : Prop where
  L_eq : Ty.L = fac T hc w₀
  prime : q.Prime
  ne : q ≠ p
  good : A.Good q
  off : (q : 𝓞 E) ∉ w₀.1.asIdeal
  half : Half q W
  iw : ∀ w ∈ W, (fac T hc w).Fact Ty.K (GlobalTheory.SmGL.iwahori (w.1.adicCompletion E) (Fin n))
  int : ∀ k ∈ Ty.K, Integ S.L k
def Away {S : Setup A n p} (T : Tr S) (hc : LocComm) {w₀ : Spl E p} (W : Finset (Spl E p))
    (Ty : TyLev S.G.GAf (GL (Fin n) (w₀.1.adicCompletion E))) : Submodule ℂ (S.G.GAf → ℂ) :=
  Submodule.span ℂ {f | ∃ h, Ty.L.pr h = 1 ∧ (∀ w ∈ W, (fac T hc w).pr h = 1) ∧ f = Ty.tf h}
def AuxiliaryPrimeFunction : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p) (T : Tr S) (hc : LocComm)
    (w₀ : Spl E p) (q : ℕ) (W : Finset (Spl E p)) (Ty : TyLev S.G.GAf (GL (Fin n) (w₀.1.adicCompletion E))), Data T hc w₀ q W Ty →
    ∃ u ∈ Hecke ℂ Ty.K₀, ∃ u' ∈ Hecke ℂ Ty.K₀, conv Ty.K₀ (Ty.tf 1) u = u ∧ conv Ty.K₀ u (Ty.tf 1) = u ∧ conv Ty.K₀ u' u = Ty.tf 1 ∧
      (∀ f ∈ Away T hc W Ty, conv Ty.K₀ u f = conv Ty.K₀ f u) ∧
      ∀ m : ℕ, 1 ≤ m → ∃ X : ∀ w : Spl E p, Set (GL (Fin n) (w.1.adicCompletion E)),
        (∀ w ∈ W, ∀ x ∈ X w, (x : Matrix (Fin n) (Fin n) (w.1.adicCompletion E)).charpoly.Separable ∧
          ∀ a, InSc (GlobalTheory.SmGL.iwahori (w.1.adicCompletion E) (Fin n) : Set _) a → a * x ∈ X w) ∧
        ∀ g, powFn Ty.K₀ u (Ty.tf 1) m g ≠ 0 → Integ S.L g⁻¹ ∧ ∀ w ∈ W, (fac T hc w).pr g ∈ X w
def SpecTr : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p), S.G.a = 1 →
    ∀ (T : Tr S) (hc : LocComm) (w₀ : Spl E p) (q : ℕ) (W : Finset (Spl E p))
    (Ty : TyLev S.G.GAf (GL (Fin n) (w₀.1.adicCompletion E))), Data T hc w₀ q W Ty →
    ∀ (N : ℕ) (Lv : S.G.Level), Lv.K.toSubgroup = S.L.KN N → Ty.K₀ = S.L.KN N →
    (∃ Kw : Subgroup (GL (Fin n) (w₀.1.adicCompletion E)), IsOpen (Kw : Set (GL (Fin n) (w₀.1.adicCompletion E))) ∧
      IsCompact (Kw : Set (GL (Fin n) (w₀.1.adicCompletion E))) ∧ Ty.L.Fact Ty.K₀ Kw) →
    IsOpen (Ty.J : Set (GL (Fin n) (w₀.1.adicCompletion E))) → IsCompact (Ty.J : Set (GL (Fin n) (w₀.1.adicCompletion E))) →
    (∀ (σ : SmIrr (GL (Fin n) (w₀.1.adicCompletion E))) (v : σ.V), v ≠ 0 → (∀ g : Ty.J, σ.ρ g v = ((Ty.ψ g : ℂˣ) : ℂ) • v) →
      GlobalTheory.SmGL.IsCuspidal σ.ρ) →
    ∀ (lam : (S.D.F →+* ℂ) → Fin S.G.n → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ξ : Representation ℂ (S.G.Cˣ × ℚˣ) V), IsWt S.L lam ξ →
    ∀ (J : Type) (ψ : J → S.G.GAf → ℂ) (θ : J → ℂ), (∀ j, ψ j ∈ Hecke ℂ Ty.K₀) →
      (∀ j, conv Ty.K₀ (ψ j) (Ty.tf 1) ∈ Away T hc W Ty) →
      (∀ j j', conv Ty.K₀ (ψ j) (conv Ty.K₀ (ψ j') (Ty.tf 1)) = conv Ty.K₀ (ψ j') (conv Ty.K₀ (ψ j) (Ty.tf 1))) →
      (∀ j a, ψ j a ≠ 0 → ∀ w ∈ W, InSc (GlobalTheory.SmGL.iwahori (w.1.adicCompletion E) (Fin n) : Set _) ((fac T hc w).pr a)) →
      HasEig S.G ξ Ty.K₀ ψ θ (Ty.tf 1) → ∃ f, IsFnL S.L N f ∧ Spec S.L lam (S.L.KN N) ψ θ f
end UpperTheory.Gal.Spc


