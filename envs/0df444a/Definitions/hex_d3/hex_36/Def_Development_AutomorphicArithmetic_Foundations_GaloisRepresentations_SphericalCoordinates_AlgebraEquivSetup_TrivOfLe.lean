-- Prove2me | Definitions.hex_d3.hex_36.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_TrivOfLe
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_TrivOfLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:32:21.341741+00:00
-- url     : https://prove2.me/theorems/d336c6dd-7de5-51b6-9b0b-14d0a727a46d
-- title:
--   Triv Of Le
-- statement:
--   Definitions and structural lemmas for Triv Of Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/TrivOfLe.lean

import Mathlib
import Definitions.hex_86.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_VecCoord
import Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
import Definitions.hex_80.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_InvTMemSim
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_2e.hex_12.Thm_UpperTheory_Gal_CertificateRingHomMap_Cert_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG
open GlobalTheory.LFun (KGL satEig)
open GlobalTheory.CongL (SatU)
open GlobalTheory.Cong (Apart)
open UpperTheory.Gal.CertificateRingHomMap (GUf Plc comp lev GLw IsCen mat sim)
open UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Pl UpperTheory.Gal.Spc
open scoped TensorProduct Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.W2.Seed
def TyLev.kerK {X M : Type} [Group X] [Group M] (T : TyLev X M) : Subgroup X :=
  ((T.ψ.comp ((T.L.pr.comp T.K.subtype).codRestrict T.J fun k => T.fact.2 k k.2)).ker).map T.K.subtype
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {A : Arith E} {n p : ℕ} [Fact p.Prime] {S : Setup A n p}
def FacEq : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
  (F : Frame S) (hc : LocComm) (w : Spl E p), IsFac F w (fac F.tr hc w) ∧ ∀ L, IsFac F w L → L = fac F.tr hc w
def LevSec : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
  (T : Tr S) (S₀ : Finset (Plc E)) (Kw : ∀ w : Plc E, Subgroup (GLw n w)), (∀ u ∈ S₀, (p : 𝓞 E) ∉ u.asIdeal) →
  (∀ k ∈ lev S₀ Kw, T.sec (T.j k) ∈ lev S₀ Kw) ∧
  ∀ k : GUf E n, (∀ w : Plc E, (p : 𝓞 E) ∉ w.asIdeal → comp w k = 1) → (∀ w : Plc E, (p : 𝓞 E) ∈ w.asIdeal → comp w k ∈ KGL w n) →
    (∀ u ∈ S₀, (1 : GLw n u) ∈ Kw u) → k ∈ lev S₀ Kw
def IsCongGrp (N : ℕ) (w : Plc E) (K : Subgroup (GLw n w)) : Prop := ∀ y, y ∈ K ↔ Cong1 N w y ∧ Cong1 N w y⁻¹
def CongGrpEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n N : ℕ), 0 < N → ∀ w : Plc E, ∃ K : Subgroup (GLw n w),
  IsCongGrp N w K ∧ IsOpen (K : Set (GLw n w)) ∧ IsCompact (K : Set (GLw n w)) ∧ K ≤ KGL w n ∧
    (∀ a ∈ KGL w n, ∀ y, a * y * a⁻¹ ∈ K ↔ y ∈ K) ∧ ((N : 𝓞 E) ∈ w.asIdeal → K ≤ Iw n w) ∧ Iw n w ≤ KGL w n
def CongConj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n N : ℕ) (w : Plc E) (g : GUf E n), sim g = 1 →
  Cong1 N w (comp w g)⁻¹ → Cong1 N (CertificateRingHomMap.cj w) (comp (CertificateRingHomMap.cj w) g)
def KNFact : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
  (F : Frame S) (w : Spl E p) (L : Loc S.G.GAf (GLw n w.1)), IsFac F w L → ∀ q : ℕ, q.Prime → A.Good q → (q : 𝓞 E) ∈ w.1.asIdeal →
  ∀ N : ℕ, 0 < N → ∀ K : Subgroup (GLw n w.1), IsCongGrp N w.1 K → L.Fact (S.L.KN N) K
def SiteFact : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
  (F : Frame S) (x : E), Gen A x → ∀ (N : Lv p) (w : Spl E p) (σ : Site S N w.1) (L : Loc S.G.GAf (GLw n w.1)), IsFac F w L →
  L.Fact σ.K₀ (KGL w.1 n)
def CuspTh : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Plc E) (σ : SmIrr (GLw n w)),
  ∃ σ' : SmIrr (GLw n w), ∃ e : σ.V ≃ₗ[ℂ] σ'.V, (∀ (g g' : GLw n w) v, g'.val = (g⁻¹).valᵀ → σ'.ρ g' (e v) = e (σ.ρ g v)) ∧
    (GlobalTheory.SmGL.IsCuspidal σ'.ρ → GlobalTheory.SmGL.IsCuspidal σ.ρ)
def Denom : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G) (h : G.GAf),
  ∃ c : ℕ, 0 < c ∧ c.Coprime p ∧ ∀ v ∈ LaHat D, c • L.actG h v ∈ LaHat D
def LocConj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w w' : Plc E) (hw : IsSplitAt w) (hw' : IsSplitAt w'),
  ¬ Apart w' w → ∀ y' : GLw n w', ∃ y : GLw n w, CertificateRingHomMap.loc hw' y' = CertificateRingHomMap.loc hw y
def CenFacts : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ), 0 < n → ∀ x : E, Gen A x →
  ∀ q : ℕ, q.Prime → A.SplitK q → ∀ w : Plc E, (q : 𝓞 E) ∈ w.asIdeal → ∀ z : GUf E n, IsCen x w z →
  (∀ g, z * g = g * z) ∧ ∀ u : Plc E, (q : 𝓞 E) ∉ u.asIdeal → comp u z = 1
def StabKer : Prop := ForData fun _ _ _ _ _ _ _ _ S F _ _ _ _ V r _ _ _ Ty => ∀ k, Stab F V k → k ∈ S.L.KN r → k ∈ Ty.kerK
def SeenShape : Prop := ForData fun E _ _ _ _ n p _ S F x U _ _ V r W N L Ty => ∀ (g : Mem S.L N) (θ : ℂ), Seen F V r g θ →
  g.K ≤ Ty.kerK ∧ ((IsDeckM g ∧ g.h ∈ Ty.kerK ∧ θ = 1) ∨
  ∃ (w : Spl E p) (t : GLw n w.1) (z : GUf E n) (i : ℕ) (B : Multiset ℂˣ), Free V w.1 ∧ (∀ u ∈ W, Apart w.1 u.1) ∧ i ≤ n ∧ IsT w.1 i t ∧
    IsCen x w.1 z ∧ SatU U w.1 B ∧ (∀ u : Plc E, (p : 𝓞 E) ∈ u.asIdeal → comp u z = 1) ∧
    g.h⁻¹ = (L w).loc t⁻¹ * F.j (z ^ i)⁻¹ ∧ Ty.Cen (F.j (z ^ i)⁻¹) ∧ (∀ u ∈ W, (L u).pr g.h = 1) ∧ (L w).Fact g.K (KGL w.1 n) ∧
    θ = (idx g : ℂ) * (satEig (Ideal.absNorm w.1.asIdeal) n B i * (((V.κ.val w.1 : ℂˣ) : ℂ)⁻¹) ^ i))
def SeenActs : Prop := ForData fun _ _ _ _ _ _ _ _ S F _ _ _ _ V r _ N _ Ty => ∀ (g : Mem S.L N) (θ : ℂ), Seen F V r g θ →
  (∀ a, g.fn a ≠ 0 → ∃ k ∈ Ty.K, g.h * k * a ∈ Ty.K) ∧
  (IsDeckM g → g.h ∈ Ty.kerK → Ty.Acts g.fn 1 1) ∧
  ∀ (M' : Type) [Group M'] (L' : Loc S.G.GAf M') (Kw : Subgroup M') (t : M') (z : S.G.GAf), L'.Fact Ty.K Kw → L'.Fact g.K Kw → Ty.L.Apart L' →
    Ty.Cen z → g.h⁻¹ = L'.loc t * z → Ty.Acts g.fn (idx g) g.h⁻¹
def ActsConv : Prop := ∀ (X M : Type) [Group X] [Group M] (T : TyLev X M) (ψ : X → ℂ) (c : ℂ) (h : X), T.Acts ψ c h →
  conv T.K₀ ψ (T.tf 1) = c • T.tf h ∧ ∀ (c' : ℂ) (h' : X), T.L.pr h' = 1 →
    conv T.K₀ ψ (c' • T.tf h') = (c * c') • conv T.K₀ (T.tf h) (T.tf h')
def TEig : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 0 < n → ∀ (x : E) (U : Submodule ℂ (UA E n → ℂ)) (w₀ : Plc E)
  (Up : Plc E → Prop) (V : Vec x U w₀ Up) (w : Plc E) (hw : IsSplitAt w), Free V w → ∀ (i : ℕ), i ≤ n → ∀ t, IsT w i t → ∀ z, IsCen x w z →
  ∀ B, SatU U w B → ∀ g : GUf E n,
    ∑ᶠ y : GLw n w ⧸ KGL w n, dosetInd ℂ (KGL w n) t⁻¹ y.out • V.Φ (CertificateRingHomMap.th (g * (z ^ i)⁻¹ * CertificateRingHomMap.loc hw y.out)) =
      (satEig (Ideal.absNorm w.asIdeal) n B i * (((V.κ.val w : ℂˣ) : ℂ)⁻¹) ^ i) • V.Φ (CertificateRingHomMap.th g)
def PhiTy : Prop := ForData fun E _ _ _ _ n p _ _ F _ _ _ _ V _ _ _ _ Ty =>
  (fun h => V.Φ (CertificateRingHomMap.th (F.tr.sec h))) ≠ 0 ∧ Ty.IsTy (fun h => V.Φ (CertificateRingHomMap.th (F.tr.sec h))) ∧
  (∀ g : GUf E n, (∀ w : Plc E, (p : 𝓞 E) ∈ w.asIdeal → comp w g ∈ KGL w n) → V.Φ (CertificateRingHomMap.th (F.tr.sec (F.j g))) = V.Φ (CertificateRingHomMap.th g)) ∧
  ∀ k : GUf E n, (∀ w : Plc E, (p : 𝓞 E) ∉ w.asIdeal → comp w k = 1) → (∀ w : Plc E, (p : 𝓞 E) ∈ w.asIdeal → comp w k ∈ KGL w n) →
    ∀ g, V.Φ (CertificateRingHomMap.th (g * k)) = V.Φ (CertificateRingHomMap.th g)
end UpperTheory.Gal.W2.Seed


