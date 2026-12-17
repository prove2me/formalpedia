-- Prove2me | Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:57:38.434662+00:00
-- url     : https://prove2.me/theorems/7387b3d7-72d7-525a-828e-7c2969116b23
-- title:
--   Length Letters
-- statement:
--   Definitions and structural lemmas for Length Letters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LengthLetters.lean

import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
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
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_d9.hex_99.Thm_GlobalTheory_Proof_LetterConjugation_letters_spec
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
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
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat
open scoped Classical
open Formalism.MainNotions.DIV.Cons (intO)
open Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam MonObj Limits GlobalTheory.HalfGeo GlobalTheory.EqHalf
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EqHalf
section Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  (t : SAB H X)
def DlogVals {p : ℕ} [Fact p.Prime] (xO : Sp ↥(intO ℂ_[p]) ⟶ X) {n N g : ℕ} (χ : Fin N → TorsChar t xO (p ^ n))
    (u : Fin g → (Sp (DualNumber ℂ_[p]) ⟶ t.G.left)) (Mc : Matrix (Fin N) (Fin g) ℂ_[p]) : Prop :=
  ∀ (vO : Sp (DualNumber ↥(intO ℂ_[p])) ⟶ t.G.left) (cf : Fin g → ℂ_[p]), IsTanAtG t xO vO →
    IsCombAtG t (spMap (intO ℂ_[p]).subtype ≫ xO) u cf (spMap (dualMap (intO ℂ_[p]).subtype) ≫ vO) →
    ∀ m, ∃ r : ↥(intO ℂ_[p]), (r : ℂ_[p]) = ∑ l, Mc m l * cf l ∧
      ∀ w : Over.mk (spMap (algebraMap ↥(intO ℂ_[p]) (DualNumber (↥(intO ℂ_[p]) ⧸ Ideal.span {(p : ↥(intO ℂ_[p])) ^ n}))) ≫ xO) ⟶ t.G,
        w.left = spMap (dualMap (Ideal.Quotient.mk (Ideal.span {(p : ↥(intO ℂ_[p])) ^ n}))) ≫ vO →
          ((χ m).χ _ w : DualNumber (↥(intO ℂ_[p]) ⧸ Ideal.span {(p : ↥(intO ℂ_[p])) ^ n})).snd =
            Ideal.Quotient.mk (Ideal.span {(p : ↥(intO ℂ_[p])) ^ n}) r
def Equivar {O : Type} [CommRing O] {x : Sp O ⟶ X} {q N : ℕ} (χ : Fin N → TorsChar t x q)
    (ρ : 𝓞 E →+* Matrix (Fin N) (Fin N) ℤ) : Prop :=
  ∀ (α : 𝓞 E) (B : Type) [CommRing B] [Algebra O B] [Module.Finite O B]
    (w : Over.mk (spMap (algebraMap O B) ≫ x) ⟶ t.G), w ^ q = 1 →
      ∀ m, (χ m).χ B (w ≫ t.act.act α) = ∏ m', (χ m').χ B w ^ ρ α m m'
end Gen
section Setup
variable {D : D7} (O : Setup D) (c : O.s.Comp)
theorem length_letters : (letters O.S.Dw).length = D.R.f * O.N :=
  (GlobalTheory.Proof.LetterConjugation.letters_spec D O.A O.N O.j O.S O.κ O.s).1
def letterAt (l : Fin (D.R.f * O.N)) : Letter O.S.Dw := (letters O.S.Dw).get (Fin.cast (length_letters O).symm l)
def frAt (y : (O.Φ.C c).Y.X) :=
  ((O.Φ.C c).gr_spec y).choose_spec.choose
def dgOf (y : (O.Φ.C c).Y.X) (l : Fin (D.R.f * O.N)) : (O.Φ.C c).Y.Fnˣ :=
  ((O.Φ.C c).gr_spec y).choose_spec.choose_spec.choose (letterAt O l).1 (letterAt O l).2
variable {v : HeightOneSpectrum (𝓞 D.what₂.LL)} [Fact (resP v).Prime] (e : Ext v) (y : AlgPt (O.Φ.C c).Y)
def psiAt : (O.Φ.C c).Y.X.presheaf.stalk (below y.1) →+* ℂ_[resP v] :=
  (ioOf (resP v) e).comp (Scheme.stalkClosedPointTo y.1).hom
def ptAt : Sp ℂ_[resP v] ⟶ O.s.T.Z.X :=
  spMap (psiAt O c e y) ≫ stalkPt (O.Φ.C c).Y (below y.1) ≫ (O.Φ.C c).π ≫ genι O.s.T.Z
def uAt (l : Fin (D.R.f * O.N)) : Sp (DualNumber ℂ_[resP v]) ⟶ O.s.T.Z.t.G.left :=
  spMap (dualMap (psiAt O c e y)) ≫ (frAt O c (below y.1)).v (letterAt O l).1 (letterAt O l).2
def WeilData {n : ℕ} (xO : Sp ↥(intO ℂ_[resP v]) ⟶ O.s.T.Z.X)
    (χ : Fin (D.R.f * O.N + D.R.f * O.N) → TorsChar O.s.T.Z.t xO (resP v ^ n))
    (B : Matrix (Fin (D.R.f * O.N + D.R.f * O.N)) (Fin (D.R.f * O.N + D.R.f * O.N)) ℤ) : Prop :=
  ∃ (yy : Sp ℂ_[resP v] ⟶ O.s.Xo.XF O.κ.c) (s : Fin (D.R.f * O.N + D.R.f * O.N) → (Over.mk yy ⟶ O.s.T.Z.oF.t.G))
    (ζ : ℂ_[resP v]ˣ), IsPrimitiveRoot ζ (resP v ^ n) ∧ HasPoint O.s.T.Z.oF.t O.s.T.Z.m.φ xO yy ∧
    IsGram O.s.T.Z.oF.t (resP v ^ n) s ζ B ∧ ∀ m, IsWeilChar O.s.T.Z.oF.t O.s.T.Z.m.φ (s m) (χ m)
def PtData (b : Module.Basis (Fin (D.R.f * O.N + D.R.f * O.N)) ℤ O.S.Dw.La) (n : ℕ)
    {v : HeightOneSpectrum (𝓞 D.what₂.LL)} (hp : (resP v).Prime) (e : Ext v) (y : AlgPt (O.Φ.C c).Y) {Ch : Type}
    (inC : Ch → Prop) (M : Ch → Matrix (Fin (D.R.f * O.N + D.R.f * O.N)) (Fin (D.R.f * O.N)) (AlgebraicClosure D.what₂.LL)) :
    Prop :=
  haveI : Fact (resP v).Prime := ⟨hp⟩
  ∃ (xO : Sp ↥(intO ℂ_[resP v]) ⟶ O.s.T.Z.X)
    (χ : Fin (D.R.f * O.N + D.R.f * O.N) → TorsChar O.s.T.Z.t xO (resP v ^ n)),
    spMap (intO ℂ_[resP v]).subtype ≫ xO = ptAt O c e y ∧ Gens χ ∧ WeilData O xO χ (gram O.S.Dw b) ∧
      Equivar O.s.T.Z.t χ (chiAct O.S.Dw b) ∧
      ∀ a, inC a → DlogVals O.s.T.Z.t xO χ (uAt O c e y) ((M a).map (ioOf (resP v) e))
abbrev wholeA (P : Finset ℕ) (R : ℝ) (i : Fin (D.R.f * O.N)) : Adl (cxSt D.what₂.LL) (O.Φ.C c).Y :=
  adlOf (O.Φ.C c) (O.met.hm c) (wholeSym (ArIn.ind P) (some R) (Sum.inl i : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N)))
abbrev eigA (P : Finset ℕ) (R : ℝ) (i : Fin (D.R.f * O.N)) : Adl (cxSt D.what₂.LL) (O.Φ.C c).Y :=
  adlOf (O.Φ.C c) (O.met.hm c) (eigSym O.S.Dw (ArIn.ind P) (some R) (Sum.inl i : Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N)))
end Setup
end GlobalTheory.EqHalf


