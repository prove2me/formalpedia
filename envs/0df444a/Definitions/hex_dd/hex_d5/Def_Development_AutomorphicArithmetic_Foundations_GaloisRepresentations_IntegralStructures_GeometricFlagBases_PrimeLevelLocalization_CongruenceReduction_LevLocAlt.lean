-- Prove2me | Definitions.hex_dd.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_CongruenceReduction_LevLocAlt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_CongruenceReduction_LevLocAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:56:08.503486+00:00
-- url     : https://prove2.me/theorems/ddd531cd-527d-5215-a0ab-fe16ddc8224e
-- title:
--   Lev Loc Alt
-- statement:
--   Definitions and structural lemmas for Lev Loc Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/PrimeLevelLocalization/CongruenceReduction/LevLocAlt.lean

import Definitions.hex_7e.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PrimeProj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_LBC_IsTwInt_conj
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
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
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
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
import Theorems.hex_c0.hex_f4.Thm_GlobalTheory_UT_PrimPull_CoefPull_off
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_13.hex_de.Thm_GlobalTheory_ZH_TorsCrd_cen
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int
import Theorems.hex_2e.hex_12.Thm_UpperTheory_Gal_CertificateRingHomMap_Cert_map
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.LKDef
open GlobalTheory.LFun (KGL)
open UpperTheory.Gal.CertificateRingHomMap (GUf Plc GLw AfQ sim comp loc SameK IsCen cj)
open UpperTheory.Gal.W2.Seed (Arith Setup)
attribute [local instance] Ideal.Quotient.field
namespace UpperTheory.Gal.Int.Geo.Pl.Tj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def IntM (u : Plc E) (M : Matrix (Fin n) (Fin n) (u.adicCompletion E)) : Prop := ∀ i k, M i k ∈ u.adicCompletionIntegers E
structure Shp (x : E) (w : Plc E) (i : ℕ) (g : GUf E n) : Prop where
  at_w : IsT w i (comp w g)
  off : ∀ u, u ≠ w → ¬ SameK x (cj u) w → comp u g = 1
  cen : ∀ u, u ≠ cj w → SameK x (cj u) w →
    (comp u g).val = ((Ideal.absNorm w.asIdeal ^ i : ℕ) : u.adicCompletion E) • (1 : Matrix (Fin n) (Fin n) _)
  int : ∀ u, IntM u (comp u g).val
  back : ∀ u, IntM u (((Ideal.absNorm w.asIdeal ^ i : ℕ) : u.adicCompletion E) • (comp u g⁻¹).val)
  sim : ∀ v : Plc ℚ, Valued.v (((sim g : AfQˣ) : AfQ) v) = Valued.v ((Ideal.absNorm w.asIdeal ^ i : ℕ) : v.adicCompletion ℚ)
def CjEnt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (g : GUf E n) (w : Plc E) (i k : Fin n),
    cj (cj w) = w ∧ Valued.v ((comp (cj w) g).val i k) =
      Valued.v (GroundTheory.Global.AdeleBaseChange.finiteAdeleMap ℚ E ((sim g : AfQˣ) : AfQ) w * (comp w g⁻¹).val k i)
def CjInt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (g : GUf E n) (w : Plc E),
    (comp w g ∈ KGL w n → comp (cj w) g ∈ KGL (cj w) n → 0 < n →
      Valued.v (GroundTheory.Global.AdeleBaseChange.finiteAdeleMap ℚ E ((sim g : AfQˣ) : AfQ) w) = 1) ∧
    (Valued.v (GroundTheory.Global.AdeleBaseChange.finiteAdeleMap ℚ E ((sim g : AfQˣ) : AfQ) w) = 1 → comp w g ∈ KGL w n →
      comp (cj w) g ∈ KGL (cj w) n)
def ShpOf : Prop :=
  Sides → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n : ℕ) (x : E), Gen A x → ∀ q : ℕ, q.Prime → A.SplitK q →
    ∀ w : Plc E, (q : 𝓞 E) ∈ w.asIdeal → ∀ (hw : IsSplitAt w) (i : ℕ), i ≤ n → ∀ (t : GLw n w) (z : GUf E n), IsT w i t → IsCen x w z →
      Shp x w i (loc hw t * z ^ i)
def AtSite (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
    (_F : Frame S) (N : Lv p) (w : Plc E) (_σ : Site S N w) (_i : ℕ) (_g : GUf E n), Prop) : Prop :=
  Sides → Dict → LevBasic → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime]
    (S : Setup A n p) (F : Frame S) (x : E), Gen A x → ∀ (N : Lv p) (w : Plc E) (σ : Site S N w) (i : ℕ), i ≤ n →
    ∀ g : GUf E n, Shp x w i g → P E A n p S F N w σ i g
def TCong : Prop := AtSite fun E _ _ _ _ _ _ _ S F _ w σ _ g =>
  (∀ m : ℕ, m.Coprime σ.q → S.L.CongOne m (F.j g)) ∧
    ∀ 𝔞 : Ideal (𝓞 E), 𝔞 ⊔ w.asIdeal = ⊤ → (∃ e : ℕ, uId S.D σ.q σ.r ^ e ≤ 𝔞) → CongId S.L 𝔞 (F.j g)
def TKill : Prop := AtSite fun E _ _ _ _ _ _ _ S F _ w _ _ g =>
  ∃ s : 𝓞 E, s ∉ w.asIdeal ∧ ∀ y ∈ w.asIdeal, ∀ v ∈ LaHat S.D, ∃ v' ∈ LaHat S.D, S.L.actG (F.j g) v' = mulF S.D (s * y) v
def TCard : Prop := AtSite fun _ _ _ _ _ _ _ _ S F _ w _ i g =>
  (((LaHat S.D).map (S.L.actG (F.j g)).toAddMonoidHom) ⊔ idHat S.D w.asIdeal).relIndex (LaHat S.D) = Ideal.absNorm w.asIdeal ^ i
def TMult : Prop := AtSite fun _ _ _ _ _ _ p _ S F _ w _ i g =>
  Integ S.L (F.j g) ∧ (∃ t t' : AfP p, IsIntAf t ∧ IsIntAf t' ∧ t * t' = 1 ∧
    F.ρ (sim g : AfQˣ) = ((Ideal.absNorm w.asIdeal ^ i : ℕ) : AfP p) * t) ∧
    ∀ v ∈ LaHat S.D, ∃ v' ∈ LaHat S.D, S.L.actG (F.j g) v' = (Ideal.absNorm w.asIdeal ^ i) • v
def LocIdx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Plc E) (i : ℕ), i ≤ n → ∀ t : GLw n w, IsT w i t →
    ∀ [w.asIdeal.IsMaximal], ((KGL w n).comap (MulAut.conj t).toMonoidHom).relIndex (KGL w n) =
      Nat.card (crystallineComparison.Gr (𝓞 E ⧸ w.asIdeal) (Fin n → 𝓞 E ⧸ w.asIdeal) i)
def LevLoc : Prop := AtSite fun _ _ _ _ _ n _ _ _ F _ w σ _ g =>
  (∀ k, F.j k ∈ σ.K₀ → comp w k ∈ KGL w n) ∧ (∀ κ ∈ KGL w n, ∃ k, F.j k ∈ σ.K₀ ∧ comp w k = κ) ∧
    ∀ k, F.j k ∈ σ.K₀ → (F.j (g * k * g⁻¹) ∈ σ.K₀ ↔ comp w (g * k * g⁻¹) ∈ KGL w n)
end UpperTheory.Gal.Int.Geo.Pl.Tj


