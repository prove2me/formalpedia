-- Prove2me | Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:48:49.953589+00:00
-- url     : https://prove2.me/theorems/e79960d5-47c9-5dba-b861-e0cefc84f53b
-- title:
--   Exists Idempotent Hecke Operator With Regular Support Alt
-- statement:
--   Definitions and structural lemmas for Exists Idempotent Hecke Operator With Regular Support Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/ExistsIdempotentHeckeOperatorWithRegularSupportAlt.lean

import Mathlib
import Definitions.hex_3a.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryPrimeFunction
import Definitions.hex_7e.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PrimeProj
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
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
import Theorems.hex_ea.hex_d4.Thm_GlobalTheory_PerfdLat_PrismData_nonempty
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_d8.hex_f7.Thm_GlobalTheory_Published_CycPerfd_nonempty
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
import Theorems.hex_b0.hex_36.Thm_GlobalTheory_SS_WeakNeron_nonempty
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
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
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_ZM_SFam_nonempty
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_4a.hex_70.Thm_GroundTheory_LocalField_NormalLatticeData_nonempty
import Theorems.hex_56.hex_f2.Thm_P2M_GlobalTheory_ZH_TwSec___eq_b4188f5c84f4
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open UpperTheory.Gal.CertificateRingHomMap (GUf Plc comp cj lev GLw)
open UpperTheory.Gal.LocalSmoothExtension UpperTheory.Gal.W2.Seed
open UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Pl
open Formalism.UG (Hecke conv)
open scoped TensorProduct Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.Spc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {A : Arith E} {n p : ℕ} [Fact p.Prime] {S : Setup A n p}
def Extra (S : Setup A n p) (j : GUf E n →* S.G.GAf) : Prop :=
  (∀ w : Plc E, (p : 𝓞 E) ∉ w.asIdeal → ∃ P : Pl S.G (w.adicCompletion E), ∀ g, P.at (j g) = (comp w g).val) ∧
  ∀ q : ℕ, q.Prime → q ≠ p → ∀ g : GUf E n, (∀ w : Plc E, (q : 𝓞 E) ∈ w.asIdeal → (comp w g).val.charpoly.Separable) →
    GlobalTheory.LKCx.RegAf S.G (j g)
def PlTr : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p) (T : Tr S)
  (w : Plc E), (p : 𝓞 E) ∉ w.asIdeal → ∃ P : Pl S.G (w.adicCompletion E), ∀ g, P.at (T.j g) = (comp w g).val
def RegTr : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p) (T : Tr S)
  (q : ℕ), q.Prime → q ≠ p → ∀ g : GUf E n, (∀ w : Plc E, (q : 𝓞 E) ∈ w.asIdeal → (comp w g).val.charpoly.Separable) →
    GlobalTheory.LKCx.RegAf S.G (T.j g)
def IsFac (F : Frame S) (w : Spl E p) (L : Loc S.G.GAf (GLw n w.1)) : Prop :=
  (∀ g, L.pr (F.j g) = comp w.1 g) ∧ ∀ y, L.loc y = F.j (CertificateRingHomMap.loc w.2.1 y)
def FacEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
  (F : Frame S) (w : Spl E p), ∃ L, IsFac F w L
def FacCont : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
  (F : Frame S) (w : Spl E p) (L : Loc S.G.GAf (GLw n w.1)), IsFac F w L → Continuous L.pr
def SplitC : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Lv : G.Level) (k : Type) [Field k] [TopologicalSpace k] [T2Space k] [Algebra G.F k] (P : Pl G k)
    (L : Loc G.GAf (GL (Fin G.n) k)), Continuous L.pr → (∀ g, P.at g = (L.pr g : Matrix (Fin G.n) (Fin G.n) k)) →
    ∀ Kw : Subgroup (GL (Fin G.n) k), IsOpen (Kw : Set (GL (Fin G.n) k)) → IsCompact (Kw : Set (GL (Fin G.n) k)) →
    L.Fact Lv.K.toSubgroup Kw → ∃ (_ : TopologicalSpace L.pr.ker) (_ : IsTopologicalGroup L.pr.ker) (_ : T2Space L.pr.ker)
      (S : Split P Lv.K.toSubgroup L.pr.ker), ∀ g h, S.e.symm (g, h) = L.loc g * h
def SepConj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (g : GUf E n) (w : Plc E),
  (comp w g).val.charpoly.Separable → (comp (cj w) g).val.charpoly.Separable
variable {x : E} {U : Submodule ℂ (UA E n → ℂ)} {w₀ : Plc E} {Up : Plc E → Prop}
abbrev Iw (n : ℕ) (w : Plc E) : Subgroup (GLw n w) := GlobalTheory.SmGL.iwahori (w.adicCompletion E) (Fin n)
structure SlopeTestRemainingChoices (S : Setup A n p) (V : Vec x U w₀ Up) (r : ℕ) (W : Finset (Spl E p)) : Prop where
  prime : r.Prime
  ne : r ≠ p
  good : A.Good r
  off : ∀ u ∈ V.S, (r : 𝓞 E) ∉ u.asIdeal
  half : Half r W
  nonempty : W.Nonempty
structure TyOK (F : Frame S) (V : Vec x U w₀ Up) (W : Finset (Spl E p)) (N : ℕ) (L : ∀ w : Spl E p, Loc S.G.GAf (GLw n w.1))
    (hw : IsSplitAt w₀ ∧ (p : 𝓞 E) ∉ w₀.asIdeal) (Ty : TyLev S.G.GAf (GLw n w₀)) : Prop where
  fac : ∀ w, IsFac F w (L w)
  L_eq : Ty.L = L ⟨w₀, hw⟩
  K₀_eq : Ty.K₀ = S.L.KN N
  K_iff : ∀ k, k ∈ Ty.K ↔ (∃ k', F.j k' = k ∧ F.th k' ∈ lev V.S V.Kw) ∧ ∀ w ∈ W, (L w).pr k ∈ Iw n w.1
  J_iff : ∀ y y' : GLw n w₀, y'.val = (y⁻¹).valᵀ → (y ∈ Ty.J ↔ y' ∈ V.J)
  ψ_eq : ∀ (y : Ty.J) (y' : V.J), (y' : GLw n w₀).val = ((y : GLw n w₀)⁻¹).valᵀ → Ty.ψ y = V.χ y'
def Off2 (W : Finset (Spl E p)) (L : ∀ w : Spl E p, Loc S.G.GAf (GLw n w.1)) (Ty : TyLev S.G.GAf (GLw n w₀)) :
    Submodule ℂ (S.G.GAf → ℂ) :=
  Submodule.span ℂ {f | ∃ h, Ty.L.pr h = 1 ∧ (∀ w ∈ W, (L w).pr h = 1) ∧ f = Ty.tf h}
def ForData (q : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
    (_ : Frame S) (x : E) (U : Submodule ℂ (UA E n → ℂ)) (w₀ : Plc E) (Up : Plc E → Prop) (_ : Vec x U w₀ Up) (_ : ℕ)
    (_ : Finset (Spl E p)) (_ : Lv p) (_ : ∀ w : Spl E p, Loc S.G.GAf (GLw n w.1)) (_ : TyLev S.G.GAf (GLw n w₀)), Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p) (F : Frame S)
    (x : E) (U : Submodule ℂ (UA E n → ℂ)) (w₀ : Plc E) (Up : Plc E → Prop) (V : Vec x U w₀ Up),
    Odd n → Sc S.D S.G → Gen A x → Off V p → (∃ q : ℕ, q.Prime ∧ A.Good q ∧ (q : 𝓞 E) ∈ w₀.asIdeal) →
    ∀ (r : ℕ) (W : Finset (Spl E p)), SlopeTestRemainingChoices S V r W → ∀ N : Lv p, r ∣ N.1 →
    (∀ k ∈ S.L.KN N.1, Stab F V k) → ∀ (L : ∀ w : Spl E p, Loc S.G.GAf (GLw n w.1)) hw (Ty : TyLev S.G.GAf (GLw n w₀)),
    TyOK F V W N.1 L hw Ty → q E A n p S F x U w₀ Up V r W N L Ty
def AuxiliaryInertOddPrime : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
  (x : E) (U : Submodule ℂ (UA E n → ℂ)) (w₀ : Plc E) (Up : Plc E → Prop) (V : Vec x U w₀ Up), Gen A x → ∀ X : Finset ℕ,
  ∃ r W, r ∉ X ∧ SlopeTestRemainingChoices S V r W
def TyEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
  (F : Frame S) (x : E) (U : Submodule ℂ (UA E n → ℂ)) (w₀ : Plc E) (Up : Plc E → Prop) (V : Vec x U w₀ Up), Off V p →
  ∀ (r : ℕ) (W : Finset (Spl E p)), SlopeTestRemainingChoices S V r W → ∀ N : Lv p, r ∣ N.1 → (∀ k ∈ S.L.KN N.1, Stab F V k) →
  ∃ L hw Ty, TyOK F V W N.1 L hw Ty
def TyTop : Prop := ForData fun _ _ _ _ _ n _ _ S _ _ _ w₀ _ _ _ _ N _ Ty =>
  (∃ Lv : S.G.Level, Lv.K.toSubgroup = S.L.KN N.1) ∧
  (∃ Kw : Subgroup (GLw n w₀), IsOpen (Kw : Set (GLw n w₀)) ∧ IsCompact (Kw : Set (GLw n w₀)) ∧ Ty.L.Fact Ty.K₀ Kw) ∧
  IsOpen (Ty.J : Set (GLw n w₀)) ∧ IsCompact (Ty.J : Set (GLw n w₀)) ∧ IsOpen (Ty.ψ.ker : Set Ty.J) ∧
  ∀ (σ : SmIrr (GLw n w₀)) (v : σ.V), v ≠ 0 → (∀ g : Ty.J, σ.ρ g v = ((Ty.ψ g : ℂˣ) : ℂ) • v) → GlobalTheory.SmGL.IsCuspidal σ.ρ
def TyFact : Prop := ForData fun E _ _ _ _ n p _ S _ _ _ _ _ V _ W _ L Ty =>
  (∀ w ∈ W, (L w).Fact Ty.K (Iw n w.1) ∧ Ty.L.Apart (L w) ∧ ∀ w' ∈ W, w ≠ w' → (L w).Apart (L w')) ∧
  (∀ w : Spl E p, w.1 ∉ V.S → cj w.1 ∉ V.S → (∀ u ∈ W, GlobalTheory.Cong.Apart w.1 u.1) →
    (L w).Fact Ty.K (GlobalTheory.LFun.KGL w.1 n) ∧ Ty.L.Apart (L w)) ∧
  ∃ c : ℕ, 0 < c ∧ c.Coprime p ∧ ∀ k ∈ Ty.K, ∀ v ∈ LaHat S.D, c • S.L.actG k v ∈ LaHat S.D
def ExistsIdempotentHeckeOperatorWithRegularSupport : Prop := ForData fun E _ _ _ _ n p _ S _ _ _ _ _ _ _ W _ L Ty =>
  ∃ u ∈ Hecke ℂ Ty.K₀, ∃ u' ∈ Hecke ℂ Ty.K₀, conv Ty.K₀ (Ty.tf 1) u = u ∧ conv Ty.K₀ u (Ty.tf 1) = u ∧ conv Ty.K₀ u' u = Ty.tf 1 ∧
    (∀ f ∈ Off2 W L Ty, conv Ty.K₀ u f = conv Ty.K₀ f u) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ X : ∀ w : Spl E p, Set (GLw n w.1),
      (∀ w ∈ W, ∀ y ∈ X w, y.val.charpoly.Separable ∧ ∀ a ∈ Iw n w.1, a * y ∈ X w) ∧
      ∀ g, powFn Ty.K₀ u (Ty.tf 1) m g ≠ 0 → Integ S.L g⁻¹ ∧ ∀ w ∈ W, (L w).pr g ∈ X w
def MemFn : Prop := ForData fun _ _ _ _ _ n _ _ S F _ _ _ _ V r W N L Ty => ∀ (g : Mem S.L N) (θ : ℂ), Seen F V r g θ →
  g.fn ∈ Hecke ℂ Ty.K₀ ∧ (∀ a, g.fn a ≠ 0 → ∀ w ∈ W, (L w).pr a ∈ Iw n w.1) ∧
  ((IsDeckM g ∧ θ = 1 ∧ conv Ty.K₀ g.fn (Ty.tf 1) = Ty.tf 1) ∨
    (Ty.L.pr g.h = 1 ∧ (∀ w ∈ W, (L w).pr g.h = 1) ∧
      conv Ty.K₀ g.fn (Ty.tf 1) = (idx g : ℂ) • Ty.tf g.h⁻¹))
def MemComm : Prop := ForData fun _ _ _ _ _ _ _ _ S F _ _ _ _ V r W N L Ty => ∀ (g g' : Mem S.L N) (θ θ' : ℂ),
  Seen F V r g θ → Seen F V r g' θ' → conv Ty.K₀ g.fn (Ty.tf 1) ∈ Off2 W L Ty ∧
    conv Ty.K₀ g.fn (conv Ty.K₀ g'.fn (Ty.tf 1)) = conv Ty.K₀ g'.fn (conv Ty.K₀ g.fn (Ty.tf 1))
def PhiEx : Prop := ForData fun E _ _ _ _ n p _ S F _ _ _ _ V r _ N _ Ty =>
  ∃ φ : S.G.GAf → Module.Dual ℂ V.W.Sp, φ ≠ 0 ∧ Ty.IsTy φ ∧
    (∀ g : GUf E n, (∀ w : Plc E, (p : 𝓞 E) ∈ w.asIdeal → comp w g ∈ GlobalTheory.LFun.KGL w n) → φ (F.j g) = V.Φ (F.th g)) ∧
    ∀ (g : Mem S.L N) (θ : ℂ), Seen F V r g θ → Formalism.UG.hAct Ty.K₀ g.fn φ = θ • φ
def EigEx : Prop := ForData fun E _ _ _ _ n _ _ S F _ _ _ _ V r _ N _ Ty =>
  ∃ thQ : GL (Fin n) E × ℚˣ →* GL (Fin n) E × ℚˣ, (∀ y, (thQ y).1.val = (y.1⁻¹).valᵀ ∧ (thQ y).2 = y.2⁻¹) ∧
    ∀ (J : Type) (g : J → Mem S.L N) (θ : J → ℂ), (∀ j, Seen F V r (g j) (θ j)) →
      HasEig S.G ((CertificateRingHomMap.xi V.W V.jz).comp thQ) Ty.K₀ (fun j => (g j).fn) θ (Ty.tf 1)
def SpecData : Prop := ForData fun _ _ _ _ _ _ _ _ S F _ _ _ _ V r _ N _ _ => Extra S F.j →
  ∀ (J : Type) (g : J → Mem S.L N) (θ : J → ℂ), (∀ j, Seen F V r (g j) (θ j)) →
    ∃ f, IsFnL S.L N.1 f ∧ Spec S.L V.lam (S.L.KN N.1) (fun j => (g j).fn) θ f
def SpecTopG : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
    (F : Frame S) (x : E) (U : Submodule ℂ (UA E n → ℂ)) (w₀ : Plc E) (Up : Plc E → Prop) (V : Vec x U w₀ Up),
    Odd n → Sc S.D S.G → Gen A x → Off V p → (∃ q : ℕ, q.Prime ∧ A.Good q ∧ (q : 𝓞 E) ∈ w₀.asIdeal) →
    ∀ X : Finset ℕ, ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ∉ X ∧ r₀ ≠ p ∧
      ∀ N : Lv p, r₀ ∣ N.1 → (∀ k ∈ S.L.KN N.1, Stab F V k) → ∀ (J : Type) (g : J → Mem S.L N) (θ : J → ℂ),
        (∀ j, Seen F V r₀ (g j) (θ j)) → ∃ f, IsFnL S.L N.1 f ∧ Spec S.L V.lam (S.L.KN N.1) (fun j => (g j).fn) θ f
end UpperTheory.Gal.Spc


