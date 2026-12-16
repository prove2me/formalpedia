-- Prove2me | Definitions.hex_9a.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:00:04.91754+00:00
-- url     : https://prove2.me/theorems/9a11529d-3dc8-5db1-8e34-d971d47f6398
-- title:
--   Type Slice
-- statement:
--   Definitions and structural lemmas for Type Slice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/TypeSlice.lean

import Mathlib
import Definitions.hex_6d.hex_37.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HeckeTraceSemi
import Definitions.hex_ab.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IwahoriRegularSeparable
import Definitions.hex_6c.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AddCoeff_reindex
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_e2.hex_29.Thm_GlobalTheory_MatchRigid_map_eq
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_PolFan_IsCone_reindex
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_d3.hex_48.Thm_GlobalTheory_PolFan_IsStrict_reindex
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_Toroidal_IsToricChart_forms
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_fc.hex_74.Thm_GlobalTheory_TorusQuotientLift_Graded_map_eq
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_2e.hex_12.Thm_UpperTheory_Gal_CertificateRingHomMap_Cert_map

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
open MeasureTheory Matrix NumberField Polynomial GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCx GlobalTheory.LKDef GlobalTheory.RootSumWeights GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open UpperTheory.Gal.CertificateRingHomMap (wop wmul)
open UpperTheory.Gal.LocalSmoothExtension
open Formalism.UG (Hecke conv)
open scoped TensorProduct Classical
namespace UpperTheory.Gal.Spc
def NoConst {k : Type} [Field k] [TopologicalSpace k] [MeasurableSpace k] {n : ℕ} (f : GL (Fin n) k → ℂ) : Prop :=
  ∀ (a b : ℕ) (ε : Fin n ≃ Fin a ⊕ Fin b), 0 < a → 0 < b → ∀ μ : Measure (Fin a → Fin b → k), μ.IsAddHaarMeasure →
    ∀ u : (Fin a → Fin b → k) → GL (Fin n) k,
      (∀ X, (u X : Matrix (Fin n) (Fin n) k) = Matrix.reindex ε.symm ε.symm (Matrix.fromBlocks 1 (Matrix.of X) 0 1)) →
      ∀ g h : GL (Fin n) k, ∫ X, f (g * (h⁻¹ * u X * h)) ∂μ = 0
variable {p : ℕ} [Fact p.Prime]
structure Pl (G : HTGroup p) (k : Type) [Field k] [Algebra G.F k] where
  κ : AfP p ⊗[ℚ] G.C →+* Matrix (Fin G.n) (Fin G.n) k
  ι : G.C →ₐ[G.F] Matrix (Fin G.n) (Fin G.n) k
  κ_ι : ∀ y, κ (1 ⊗ₜ y) = ι y
def Pl.at {G : HTGroup p} {k : Type} [Field k] [Algebra G.F k] (P : Pl G k) (g : G.GAf) : Matrix (Fin G.n) (Fin G.n) k :=
  P.κ (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C)
structure Split {G : HTGroup p} {k : Type} [Field k] [TopologicalSpace k] [Algebra G.F k] (P : Pl G k) (K : Subgroup G.GAf)
    (H : Type) [Group H] [TopologicalSpace H] where
  e : G.GAf ≃* GL (Fin G.n) k × H
  e_at : ∀ g, ((e g).1 : Matrix (Fin G.n) (Fin G.n) k) = P.at g
  K₀ : Subgroup (GL (Fin G.n) k)
  K' : Subgroup H
  open₀ : IsOpen (K₀ : Set (GL (Fin G.n) k))
  cpt₀ : IsCompact (K₀ : Set (GL (Fin G.n) k))
  open' : IsOpen (K' : Set H)
  cpt' : IsCompact (K' : Set H)
  map_eq : K.map e.toMonoidHom = K₀.prod K'
def Split.Cusp {G : HTGroup p} {k : Type} [Field k] [TopologicalSpace k] [MeasurableSpace k] [Algebra G.F k] {P : Pl G k}
    {K : Subgroup G.GAf} {H : Type} [Group H] [TopologicalSpace H] (S : Split P K H) (f : G.GAf → ℂ) : Prop :=
  ∀ h : H, NoConst fun g => f (S.e.symm (g, h))
def op {G : HTGroup p} {V : Type} [AddCommGroup V] [Module ℂ V] (K : Subgroup G.GAf) (f : G.GAf → ℂ) (Φ : G.GAf × Gr G 1 → V) :
    G.GAf × Gr G 1 → V := fun g => ∑ᶠ h : G.GAf ⧸ K, f h.out • Φ (g * (h.out, 1))
def HasEig (G : HTGroup p) {V : Type} [AddCommGroup V] [Module ℂ V] (ξ : Representation ℂ (G.Cˣ × ℚˣ) V) (K : Subgroup G.GAf)
    {J : Type} (ψ : J → G.GAf → ℂ) (θ : J → ℂ) (e : G.GAf → ℂ) : Prop :=
  ∃ (B : DForm G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) B.β x t),
    ∃ Φ ∈ HeckeTraceForms.forms (B.embAt x t hx) (K.prod (Kp G)) (ξ.comp (grp G B.β).subtype),
      Φ ≠ 0 ∧ op K e Φ = Φ ∧ ∀ j, op K (ψ j) Φ = θ j • Φ
def HasEigCls (G : HTGroup p) {V : Type} [AddCommGroup V] [Module ℂ V] (ξ : Representation ℂ (G.Cˣ × ℚˣ) V) (K : Subgroup G.GAf)
    {J : Type} (ψ : J → G.GAf → ℂ) (θ : J → ℂ) (e : G.GAf → ℂ) : Prop :=
  ∃ q : DFCls G, ∃ Φ ∈ HeckeTraceForms.forms (Quot.out q).emb (K.prod (Kp G)) (ξ.comp (grp G (Quot.out q).β).subtype),
    Φ ≠ 0 ∧ op K e Φ = Φ ∧ ∀ j, op K (ψ j) Φ = θ j • Φ
structure Rel {A J : Type} (m : A → A → A) (T : J → A) (e u u' : A) : Prop where
  idem : m e e = e
  eT : ∀ j, m e (m (T j) e) = m (T j) e
  eu : m e (m u e) = m u e
  TT : ∀ j j', m (T j) (m (T j') e) = m (T j') (m (T j) e)
  uT : ∀ j, m u (m (T j) e) = m (T j) (m u e)
  inv : m u' (m u e) = e
def powFn {H : Type} [Group H] (K : Subgroup H) (u e : H → ℂ) (j : ℕ) : H → ℂ := (conv K u)^[j] e
def ForPlaces (q : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Lv : G.Level) (_ : (G.GAf → ℂ) → Prop) (_ : G.GAf → Prop), Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), G.a = 1 → ∀ (Lv : G.Level)
    (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
    [Algebra G.F k] (P : Pl G k) (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (S : Split P Lv.K.toSubgroup H) (k₁ : Type) [Field k₁] [Algebra G.F k₁] (P₁ : Pl G k₁),
    q p G Lv S.Cusp fun g => (P₁.at g).charpoly.Separable
def VanForms : Prop := ForPlaces fun p _ G Lv C R => ∀ f ∈ Hecke ℂ Lv.K.toSubgroup, C f → (∀ g, f g ≠ 0 → R g) →
  ∀ (B : DForm G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) B.β x t) (y : grp G B.β),
    ¬ RegIrr G ((y.1.1 : G.Cˣ) : G.C) →
    GlobalTheory.LKCount.orbK (MonoidHom.id _) (Lv.K.toSubgroup.prod (Kp G)) (B.embAt x t hx y) (fun h => f h.1 * oneP G h.2) = 0
def VanPairs : Prop := ForPlaces fun _ _ G Lv C R => ∀ f ∈ Hecke ℂ Lv.K.toSubgroup, C f → (∀ g, f g ≠ 0 → R g) →
  ∀ P : Pair G, (∃ μ, P.Mark μ) → ¬ Irreducible P.pol → P.term Lv.K.toSubgroup f 1 (Kp G) (oneP G) = 0
def CuspIdeal : Prop := ForPlaces fun _ _ _ Lv C _ =>
  (∀ a ∈ Hecke ℂ Lv.K.toSubgroup, ∀ f ∈ Hecke ℂ Lv.K.toSubgroup, C f → C (conv Lv.K.toSubgroup a f)) ∧ C 0 ∧
  ∀ f ∈ Hecke ℂ Lv.K.toSubgroup, ∀ f' ∈ Hecke ℂ Lv.K.toSubgroup, ∀ c : ℂ, C f → C f' → C (c • f + f')
def Words : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Lv : G.Level) (J : Type) (ψ : J → G.GAf → ℂ) (e u u' : G.GAf → ℂ),
    (∀ j, ψ j ∈ Hecke ℂ Lv.K.toSubgroup) → e ∈ Hecke ℂ Lv.K.toSubgroup → u ∈ Hecke ℂ Lv.K.toSubgroup →
    Rel (conv Lv.K.toSubgroup) ψ e u u' → ∀ n : ℕ,
    powFn Lv.K.toSubgroup u e n ∈ Hecke ℂ Lv.K.toSubgroup ∧
    (∀ s, polyFn Lv.K.toSubgroup ψ s (powFn Lv.K.toSubgroup u e n) ∈ Hecke ℂ Lv.K.toSubgroup) ∧
    (∀ j j' w, wordFn Lv.K.toSubgroup ψ (j :: j' :: w) (powFn Lv.K.toSubgroup u e n) =
      wordFn Lv.K.toSubgroup ψ (j' :: j :: w) (powFn Lv.K.toSubgroup u e n)) ∧
    ∀ R : Set G.GAf, (∀ j a, ψ j a ≠ 0 → ∀ g ∈ R, a * g ∈ R) → (∀ g, powFn Lv.K.toSubgroup u e n g ≠ 0 → g ∈ R) →
      ∀ s g, polyFn Lv.K.toSubgroup ψ s (powFn Lv.K.toSubgroup u e n) g ≠ 0 → g ∈ R
def ClsMove : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (V : Type) [AddCommGroup V] [Module ℂ V] (ξ : Representation ℂ (G.Cˣ × ℚˣ) V)
    (K : Subgroup G.GAf) (J : Type) (ψ : J → G.GAf → ℂ) (θ : J → ℂ) (e : G.GAf → ℂ), HasEig G ξ K ψ θ e → HasEigCls G ξ K ψ θ e
def FinData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), G.a = 1 → Finite (DFCls G) ∧ ∀ (Lv : G.Level) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ξ : Representation ℂ (G.Cˣ × ℚˣ) V) (B : DForm G),
    FiniteDimensional ℂ (HeckeTraceForms.forms B.emb (Lv.K.toSubgroup.prod (Kp G)) (ξ.comp (grp G B.β).subtype))
def OpAlg : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Lv : G.Level) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ξ : Representation ℂ (G.Cˣ × ℚˣ) V) (B : DForm G),
    ∃ T : (G.GAf → ℂ) → Module.End ℂ (HeckeTraceForms.forms B.emb (Lv.K.toSubgroup.prod (Kp G)) (ξ.comp (grp G B.β).subtype)), T 0 = 0 ∧
      ∀ f ∈ Hecke ℂ Lv.K.toSubgroup, (∀ Φ, (T f Φ : G.GAf × Gr G 1 → V) = op Lv.K.toSubgroup f Φ) ∧
        B.trace ξ Lv.K.toSubgroup f (Kp G) (oneP G) = LinearMap.trace ℂ _ (T f) ∧
        ∀ f' ∈ Hecke ℂ Lv.K.toSubgroup, T (conv Lv.K.toSubgroup f f') = T f * T f' ∧ ∀ c : ℂ, T (c • f + f') = c • T f + T f'
def SpecAlg : Prop :=
  ∀ (Q J : Type) [Fintype Q] (W : Q → Type) [∀ q, AddCommGroup (W q)] [∀ q, Module ℂ (W q)] [∀ q, FiniteDimensional ℂ (W q)]
    (T : ∀ q, J → Module.End ℂ (W q)) (e u u' : ∀ q, Module.End ℂ (W q)) (θ : J → ℂ),
    (∀ q, Rel (· * ·) (T q) (e q) (u q) (u' q)) → (∃ q, ∃ x : W q, x ≠ 0 ∧ e q x = x ∧ ∀ j, T q j x = θ j • x) →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ a : List J →₀ ℂ, ∀ s : List J →₀ ℂ, wop θ s ≠ 0 →
      ∑ q, LinearMap.trace ℂ (W q) (wop (T q) (wmul a s) * (u q ^ n * e q)) ≠ 0
def SpecOf : Prop := ForPlaces fun p _ G Lv C R =>
  ∀ (D : Datum p) (L : GlobalTheory.LKGeo.Link D G) (lam : (D.F →+* ℂ) → Fin G.n → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ξ : Representation ℂ (G.Cˣ × ℚˣ) V), IsWt L lam ξ →
    ∀ (J : Type) (ψ : J → G.GAf → ℂ) (θ : J → ℂ) (e u u' : G.GAf → ℂ),
    (∀ j, ψ j ∈ Hecke ℂ Lv.K.toSubgroup) → e ∈ Hecke ℂ Lv.K.toSubgroup → u ∈ Hecke ℂ Lv.K.toSubgroup →
    u' ∈ Hecke ℂ Lv.K.toSubgroup → Rel (conv Lv.K.toSubgroup) ψ e u u' → C e →
    (∀ n : ℕ, 1 ≤ n → ∃ A : Set G.GAf, (∀ g ∈ A, R g ∧ RegAf G g) ∧ (∀ j a, ψ j a ≠ 0 → ∀ g ∈ A, a * g ∈ A) ∧
      ∀ g, powFn Lv.K.toSubgroup u e n g ≠ 0 → g ∈ A) →
    HasEig G ξ Lv.K.toSubgroup ψ θ e → ∃ n : ℕ, 1 ≤ n ∧ Spec L lam Lv.K.toSubgroup ψ θ (powFn Lv.K.toSubgroup u e n)
def TypeSlice : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (n : ℕ)
    (J : Subgroup (GL (Fin n) k)), IsOpen (J : Set (GL (Fin n) k)) → IsCompact (J : Set (GL (Fin n) k)) →
    ∀ χ : J →* ℂˣ, IsOpen (χ.ker : Set J) →
    (∀ (σ : GlobalTheory.CuspRep.SmIrr (GL (Fin n) k)) (v : σ.V), v ≠ 0 → (∀ g : J, σ.ρ g v = ((χ g : ℂˣ) : ℂ) • v) → GlobalTheory.SmGL.IsCuspidal σ.ρ) →
    ∀ (a b : ℕ) (ε : Fin n ≃ Fin a ⊕ Fin b), 0 < a → 0 < b → ∀ u : (Fin a → Fin b → k) → GL (Fin n) k,
      (∀ X, (u X : Matrix (Fin n) (Fin n) k) = Matrix.reindex ε.symm ε.symm (Matrix.fromBlocks 1 (Matrix.of X) 0 1)) →
      ∀ h : GL (Fin n) k, ∃ X, ∃ hX : h⁻¹ * u X * h ∈ J, χ ⟨_, hX⟩ ≠ 1
end UpperTheory.Gal.Spc


